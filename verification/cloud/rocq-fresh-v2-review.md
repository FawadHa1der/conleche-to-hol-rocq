# Focused independent review: fresh Rocq v2

Reviewer: `/root/control_actual_recovery/actual_verifier_peer`, 2026-12-14.
**No blocking source findings in the selected runner. No proof execution or
endpoint acceptance is claimed.**

Reviewed `rocq_fresh_v2.py`, SHA256
`437f1a1d9c950bb555b89a3ac7daf54d8e9eab6cceafea5e34f63e5af53120fa`
(23,016 bytes), against unchanged `rocq_fresh.py` (`b640fdbc…`) and
`rocq_extend_partial_v3.py` (`0e7ad07f…`). Current seven-test file:
`test_rocq_fresh_v2.py`, SHA256
`2aab13b9bcbbfa862a7fc51e3c062beccdab7d542ab4e1da27d43e9a29f1b23a`.

Independent inline checks executed only AST-selected pure functions and syntax
compilation: actual `3d51fe`, exit 0, 1,425 checks/comparisons and 18 rejected
cases. All 694 current and 694 mismatching source hashes give exactly the v3
compile policy. All seven exception/fallback cases agree. Invalid hashes and
missing, repeated or nonempty kernel assumption categories reject. The eight
targets reach exactly all 694 modules in dependency plan
`33f59918d404e1f7e109fffd38c01be631e65ec4b442a7c4f1322dd3d1a7377a`.
All inherited verifier functions remain byte-identical. The final author tests
also cover CLI resume/profile rejection before I/O or jobs; their source was
inspected, not rerun here.

The diff removes resume and retained-object branches, requires a new exclusive
build directory, and copies only selected `.v` sources. The added post-copy hash
check precedes every job. Source provenance, allowed roots, authoritative
`coqdep` order/adjacency, pinned version/runtime checks, tool/library inventories,
and complete pre-audit receipt/source/object checks remain intact. Dependency,
compile and audit receipts must match the fixed policy: existing v3 compile
exceptions, 4 GiB/3,600 seconds for the recursive audit, and 7 GiB reserve.

The unchanged Linux runner (`linux_job.py`, `d6b55ade…`) retains shared locking,
cgroup-aware admission, sampled process-group supervision, input/executable
rehashing and durable receipts. The final command remains recursive
`coqchk -silent -o` over the eight targets; the preserved parser requires all
four assumption/unsafe categories empty. Toolchain and repository sources are
rechecked afterward. Results retain `proof_acceptance=false` and
`full_port_complete=false`.

An early draft's copied `ext.fresh` name was reported and corrected before the
selected version. My first inline harness (`f26d41`) stopped at a Python syntax
typo before executing checks; the corrected run above passed. No runner source,
historical evidence or proof file was changed by this review.

This establishes source-level readiness for a separate fresh replay. Actual
resource fit, source/toolchain admission, compiler success, recursive kernel
results and independent endpoint review remain unobserved. Sampling is not a
hard memory reservation. This route neither passes the historical recovery gate
nor closes the project's remaining mathematical/fidelity obligations.
