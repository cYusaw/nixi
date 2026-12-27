use std::fs;
use std::hint::black_box;

use criterion::{BatchSize, Criterion, Throughput, criterion_group, criterion_main};
use nixi_core::nixbase32::{base64_decode, base64_encode, decode_nixbase32, encode_nixbase32};
use nixi_store::bundler::{
    BundleMode, build_single_file_bundle, materialize_bundle_to_cas, read_bundle_manifest,
    sanitize_dev_env_script, scan_store_references,
};
use nixi_store::nar::{NarBuilder, NarTestEntry, rewrite_nar_stream};

fn bench_nar_rewrite(c: &mut Criterion) {
    let mut file_body = vec![b'A'; 20 * 1024];
    for pos in [1024usize, 8192, 16384] {
        file_body[pos..pos + 43].copy_from_slice(b"/nix/store/00000000000000000000000000000000");
    }
    let names: Vec<Vec<u8>> = (0..100)
        .map(|i| format!("file_{i:04}.bin").into_bytes())
        .collect();
    let entries: Vec<(&[u8], NarTestEntry<'_>)> = names
        .iter()
        .map(|n| {
            (
                n.as_slice(),
                NarTestEntry::Regular {
                    executable: false,
                    contents: file_body.as_slice(),
                },
            )
        })
        .collect();
    let nar = NarBuilder::directory(&entries);
    let mut out = Vec::with_capacity(nar.len());

    let mut group = c.benchmark_group("nar");
    group.throughput(Throughput::Bytes(nar.len() as u64));
    group.bench_function("rewrite_nar_stream_2mib", |b| {
        b.iter(|| {
            out.clear();
            let res = rewrite_nar_stream(
                black_box(nar.as_slice()),
                &mut out,
                b"/tmp/nAbCd",
                64 * 1024 * 1024,
            );
            let _ = black_box(res);
        });
    });
    group.finish();
}

fn bench_bundler_hot_paths(c: &mut Criterion) {
    let mut script = String::new();
    for i in 0..250 {
        script.push_str("HOME='/home/builder'\n");
        script.push_str("export TMPDIR='/tmp/nix-build'\n");
        script.push_str(&format!(
            "VAR_{i}='/nix/store/00000000000000000000000000000000-pkg-{i}/bin'\n"
        ));
        script.push_str("declare -x CUSTOM_FLAG='hello-world'\n");
    }

    let mut group = c.benchmark_group("bundler");
    group.throughput(Throughput::Bytes(script.len() as u64));
    group.bench_function("sanitize_dev_env_script", |b| {
        b.iter(|| black_box(sanitize_dev_env_script(black_box(&script))));
    });
    group.bench_function("scan_store_references", |b| {
        b.iter(|| black_box(scan_store_references(black_box(script.as_bytes()))));
    });
    group.finish();
}

fn bench_encodings(c: &mut Criterion) {
    let sample = [0x5au8; 32];
    let b32 = encode_nixbase32(&sample);
    let b64 = base64_encode(&sample);

    let mut group = c.benchmark_group("encodings");
    group.bench_function("decode_nixbase32_32b", |b| {
        b.iter(|| black_box(decode_nixbase32(black_box(&b32))));
    });
    group.bench_function("base64_decode_32b", |b| {
        b.iter(|| black_box(base64_decode(black_box(&b64))));
    });
    group.finish();
}

fn bench_partial_miss_cas_materialization(c: &mut Criterion) {
    let Ok(dir) = tempfile::tempdir() else {
        return;
    };
    let stub = dir.path().join("stub");
    if fs::write(&stub, b"BENCH_STUB_BINARY").is_err() {
        return;
    }

    let store = dir.path().join("store");
    let mut store_paths = Vec::with_capacity(17);
    let payload = vec![b'X'; 4 * 1024];

    for i in 0..16usize {
        let name = format!("{i:032x}-shared-dep-{i:02}");
        let pkg_dir = store.join(&name).join("lib");
        if fs::create_dir_all(&pkg_dir).is_err() {
            return;
        }
        for j in 0..8usize {
            if fs::write(pkg_dir.join(format!("mod_{j:02}.so")), &payload).is_err() {
                return;
            }
        }
        store_paths.push(name);
    }

    let missing_name = "ffffffffffffffffffffffffffffffff-app-missing".to_string();
    let app_dir = store.join(&missing_name).join("bin");
    if fs::create_dir_all(&app_dir).is_err()
        || fs::write(app_dir.join("app"), b"#!/bin/sh\necho ok\n").is_err()
    {
        return;
    }
    store_paths.push(missing_name.clone());

    let bundle_path = dir.path().join("partial-miss-bundle");
    if build_single_file_bundle(
        &stub,
        &store,
        &store_paths,
        BundleMode::App {
            entrypoint: format!("{missing_name}/bin/app"),
        },
        &bundle_path,
    )
    .is_err()
    {
        return;
    }

    let Ok(Some((_, manifest))) = read_bundle_manifest(&bundle_path) else {
        return;
    };

    let cas_dir = dir.path().join("cas");
    if materialize_bundle_to_cas(&bundle_path, &manifest, &cas_dir).is_err() {
        return;
    }

    let mut group = c.benchmark_group("bundler");
    group.sample_size(20);
    group.bench_function(
        "partial_miss_cas_materialization_16_cached_1_missing",
        |b| {
            b.iter_batched(
                || {
                    let _ = fs::remove_dir_all(cas_dir.join(&missing_name));
                },
                |()| {
                    let res = materialize_bundle_to_cas(
                        black_box(&bundle_path),
                        black_box(&manifest),
                        black_box(&cas_dir),
                    );
                    let _ = black_box(res);
                },
                BatchSize::PerIteration,
            );
        },
    );
    group.finish();
}

criterion_group!(
    benches,
    bench_nar_rewrite,
    bench_bundler_hot_paths,
    bench_encodings,
    bench_partial_miss_cas_materialization
);
criterion_main!(benches);
