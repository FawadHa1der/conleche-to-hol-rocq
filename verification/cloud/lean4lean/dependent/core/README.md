# Structural injectivity in isolation

The target is [Injectivity.v](../Injectivity.v). This replay uses 19 pinned
LeanPort modules and the 74 local modules in their own namespace needed
for this result. No ConLeche module or set-theoretic model is loaded.

Run from the repository root with the pinned Linux toolchain, a LeanPort
checkout at `5aaf5789ca978a823f2bca76d8882281b61cdf79`, and a fresh path.

```sh
python3 -B verification/cloud/lean4lean/dependent/core/check.py /path/to/lean4lean-to-rocq-hol /path/to/new-build
```

[Manifest](pins.json) · [Driver](check.py) · [Explanation](../README.md)
