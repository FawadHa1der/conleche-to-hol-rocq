# Frame lemmas at row 104

The [linked replay](../hol-linux-knot-65-110-v8/README.md) stopped
with an unsolved goal in the frame module. The induction now rewrites
the scopedness hypothesis and applies it directly. The closing
frame proof supplies the three projections explicitly and specializes
the bound at zero. No theorem statement changed.

The [trial review](review.json) verifies the compile and execution
receipts and the ordered markers of all 36 selected statements
including prerequisites. [Regeneration](regenerate.log) matches the
exact traced script. Reproduce with the original sources and toolchain
in this directory using

```sh
sha256sum -c trials.tar.gz.sha256
python3 -B archive_grade_trials.py --verify . | cmp - review.json
python3 -B regenerate.py | cmp - regenerate.log
```

[15 tests](tests.log) and [replay preparation](preflight.log) passed.
The integrated proof and registration audit are pending.
`full_port_complete=false`.
