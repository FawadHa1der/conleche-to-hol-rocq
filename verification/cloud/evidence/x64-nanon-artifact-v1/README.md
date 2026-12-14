# The anonymous interner's first persistent probe

The [interner inspection](intern_nanon.json) aligns 305 bytes,
62 instruction boundaries and 19 direct transfers. The [find
inspection](nanon_find.json) aligns 351 bytes, 74 instructions and
12 transfers. Both compare pinned source code and assembly, linked
ELF bytes and the corresponding Rocq literals. The expanded [x64
suite](tests.log) passed all 93 tests with the pinned ELF enabled.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker
for piece in intern_nanon nanon_find
do
  python3 -B verification/cloud/inspect_x64_$piece.py --elf "$X64_CHECKER_ELF" --assembly con-agua-hol-light/artifact/checker.s
done
python3 -B -m unittest discover -s verification/cloud -p 'test_x64_*.py' -v
```

The [trial review](trial-review.json) checked source, object and evidence
digests for [six successful compiler trials and two failures](diagnostics.tar.gz).
The archive excludes copied objects and symbol indices. The corrected
proofs handle the caller fuel equality and addition at the boundary
between nanon_find and nanon_push.

X64DriverNanonFind extends the [checked driver](../x64-anonymous-v1/README.md)
with the twelve scalar steps through the first lookup CALL. Its
continuation exposes the lookup entry, the retained return address,
remaining stack and fuel, and agreement with the initial code bytes.
X64NanonFindMiss separately executes the lookup on the presized heap in
42 steps. It computes slot 7, takes the first empty branch, then returns
0, 0, 7 and 0 in RAX, RDI, R8 and R9. These correspond to the [generated
source result](../agua-loaded-anonymous-v1/README.md).

These trials do not constitute a recursive audit. Composing the lookup
with the enclosing driver, physical insertion, the remaining reader
frames and the full checker remain open. `full_port_complete=false`.
