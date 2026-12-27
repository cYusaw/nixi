use std::hint::black_box;
use std::io;

use criterion::{BatchSize, Criterion, Throughput, criterion_group, criterion_main};
use flate2::Compression;
use flate2::write::GzEncoder;
use nixi_core::nixbase32::{base64_decode, base64_encode, decode_nixbase32, encode_nixbase32};
use nixi_store::archive::{ExtractLimits, extract_tar_gz_hardened};
use nixi_store::bundler::{sanitize_dev_env_script, scan_store_references};
use nixi_store::nar::{NarBuilder, NarTestEntry, rewrite_nar_stream};
use tar::{Builder, Header};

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

fn build_multi_file_tar_gz(file_count: usize, file_size: usize) -> io::Result<Vec<u8>> {
    let enc = GzEncoder::new(Vec::new(), Compression::fast());
    let mut builder = Builder::new(enc);
    let payload = vec![b'x'; file_size];
    for i in 0..file_count {
        let mut header = Header::new_gnu();
        header.set_size(payload.len() as u64);
        header.set_mode(0o644);
        header.set_cksum();
        builder.append_data(
            &mut header,
            format!("dir_{}/file_{i:04}.dat", i % 5),
            payload.as_slice(),
        )?;
    }
    let enc = builder.into_inner()?;
    enc.finish()
}

fn bench_archive_extraction(c: &mut Criterion) {
    const FILE_COUNT: usize = 100;
    const FILE_SIZE: usize = 1024;
    let archive = match build_multi_file_tar_gz(FILE_COUNT, FILE_SIZE) {
        Ok(bytes) => bytes,
        Err(e) => panic!("failed to build benchmark archive: {e}"),
    };

    let mut group = c.benchmark_group("archive");
    group.sample_size(20);
    group.throughput(Throughput::Elements(FILE_COUNT as u64));
    group.bench_function("extract_tar_gz_hardened_100_files", |b| {
        b.iter_batched(
            || match tempfile::tempdir() {
                Ok(dir) => dir,
                Err(e) => panic!("failed to create benchmark tempdir: {e}"),
            },
            |tmp| {
                let count = match extract_tar_gz_hardened(
                    black_box(archive.as_slice()),
                    tmp.path(),
                    ExtractLimits::default(),
                ) {
                    Ok(n) => n,
                    Err(e) => panic!("extract_tar_gz_hardened failed: {e}"),
                };
                black_box(count);
            },
            BatchSize::PerIteration,
        );
    });
    group.finish();
}

criterion_group!(
    benches,
    bench_nar_rewrite,
    bench_bundler_hot_paths,
    bench_encodings,
    bench_archive_extraction
);
criterion_main!(benches);
