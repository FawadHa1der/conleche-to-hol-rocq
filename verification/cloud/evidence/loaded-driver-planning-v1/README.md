# Prior Linux compilation sources for the loaded driver

The [read-only inspection](origin-check.json) checked 17,985 files.
The 54 assembly modules, 612 reader modules and 1,019 source modules
are overlapping sets. There were no missing successful compiler markers.
The six .vo files common to the first two builds have identical SHA-256
digests. The incremental runner compares each candidate with the new
source and direct dependency objects before copying it.

```sh
python3 -B verification/cloud/rocq_incremental.py --check-origins \
  --prefix /workspace/.proof-native/opam/conleche-linux \
  --origin /workspace/.proof-native/linux-x64artifact-v1 \
  --origin /workspace/.proof-native/x64-anonymous-v1 \
  --origin /workspace/.proof-native/agua-checker-reset-guards-v12
```

This comparison ran no proof jobs. No source or kernel credit is added.
`full_port_complete=false`.
