# Recovering the ordered compiler inputs

On a fresh Linux workspace with the pinned tools, run
`python3 -B verification/cloud/restore_rocq_origins.py agua --ordered`
for the full private trial. The option includes the earlier audit and
main continuation. Use `--restore` for publication after the trial.
Existing shared directories must match the staged files and marker
inventory. Publication requires absent destinations for the ten new
batches. The command prints the explicit origins for a separate
`rocq_incremental.py --check-origins` validation.

The first two origins, in order, supply the [ordered audit](../agua-ordered-audit-v1/README.md).
Only their 5,982 and 20 selected modules enter that request. The main
continuation and earlier batches supply additional receipt inputs.
The intermediate builds need only the new objects and the dependencies
named in actual receipts. A previous successful marker cannot override
a failed or missing compiler result in another directory.

The [85 tests](tests.log) passed. The [focused extraction](trial-new.py)
verified [ten pairs of archives](trial-new.log) in a disposable directory
against existing parent identities and markers. All 146 fresh outputs
matched the final worker compilation, and the combined plan matched
all 6,002 modules and 57 targets. This step does not exercise a full
cold restoration or publish files. It grants no proof acceptance.
`full_port_complete=false`.
