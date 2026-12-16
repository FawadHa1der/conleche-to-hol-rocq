# Linux HOL Light registration review through row 110

[This component](component-review.json) adds 46 mathematical sources to
the [previous 405](../hol-linux-stage3-single-v1/README.md), giving 451.
The [live replay](driver.log) passed all 26 commands. The final process
ran for 529.45 seconds with a sampled peak group RSS of 403,914,752 bytes.
It passed the frame module and the later cached inference proofs.

[Independent reconstruction](checked-replay.json) reproduced the
audit and bound 288 closed exports and 102 declarations to the
original quotations. The declarations comprise 60 direct equations
and 42 recursive equations. All export term encodings matched.
Thirty declarations use different bound variable names. The
[term review](review.py) compared their typed syntax up to renaming
of bound variables. The replay also checked six generated-variable
renamings against their original terms.

Four new types have eight induction and recursion witnesses. The
registry check matched the constructor links, bijections, 124 new
constants and 116 new basic definitions. The preceding three axioms
and 34 rewrites were preserved. There are 548 loaded units including
support code. This accepts only the mathematical replay component.
Rows 111–1417, the larger correspondence and final audit remain open.

At the source revision of this run with the native builds restored,
verify the archive sidecar from the repository root, then repeat
from this directory with

```sh
python3 -B ../../check_hol_knot_replay.py --build /workspace/.proof-native/hol-linux-knot-65-110-v9 | cmp - checked-replay.json
python3 -B review.py | cmp - component-review.json
```

Use the result digest in [checked-replay.json](checked-replay.json)
for the next extension. `full_port_complete=false`.

The [next preview](next-preflight.json) authenticated this result
and selected rows 111–166 with 23 commands. Repeat from the
repository root with

```sh
python3 -B verification/cloud/hol_knot_extension.py --build /workspace/.proof-native/hol-linux-knot-111-166-v1 --predecessor /workspace/.proof-native/hol-linux-knot-65-110-v9 --result-sha256 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9
```

The preview does not execute those commands.
