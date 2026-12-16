# Extension through the core spine, failure in the core loop

The [full replay](driver.log) compiled and linked all 56 new source
files and matched the preceding OCaml registry. It reproduced the
[prior prefix](../hol-linux-knot-65-110-v9/README.md) and loaded rows
111–126, including the repaired cached memo and core spine proofs.
The initializer for row 127 stopped with `Failure("find_term")`
before the first projection monotonicity export. There is no final
theorem audit. The accepted registry remains at row 110.

The [failure review](review_failed.py) reconstructs the staged files
and commands from the pinned predecessor. It [checked](diagnosis.json)
23 receipts and 3,241 runtime inputs. The final process exited 2
after 561.733 seconds with peak sampled RSS of 407,265,280 bytes.
The [initial review](review_failed_v1.py) expected an outputs field
and raised `KeyError: 'outputs'` on the failed receipt. The corrected
check requires no outputs and accepts the absent field. The empty
first review output is preserved.

The [complete build](build.tar.gz) was compared with its original
files. Verify its [sidecar](build.tar.gz.sha256) from the repository
root. Run `python3 -B review_failed.py` in this directory with the
original Linux dependencies and source revision. The extension used
here is saved as [hol_knot_extension.py.orig](hol_knot_extension.py.orig).
For subsequent isolated checks see the [loop trials](../hol-loop-focus-v1/README.md).
`full_port_complete=false`.
