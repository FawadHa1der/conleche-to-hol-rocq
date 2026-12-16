# Recover the startup compiler origin

On a new Linux workspace with the pinned tools, run
`python3 -B verification/cloud/restore_rocq_origins.py agua --startup`
for a private trial. The option includes the ordered and linked builds.
Use `--restore` to install the files after the trial. The twelve startup
destinations must be absent. Shared earlier builds must match the
reconstructed files and compiler marker inventory. Check the printed
origins with `rocq_incremental.py --check-origins` before reuse.

The digest catalog covers twelve compact builds and eleven collections
of new compiler outputs. Attempt five had no new outputs. Attempt six
used the same parents. The third build superseded the second build's
AguaLPendingPersistentLevel proof. The final [startup selection](../agua-loaded-startup-v12/README.md)
must use all 163 retained compiles, with the later receipt for that
proof, among 3,826 modules. The older receipt stays in its original build.

All [90 fixture tests](tests.log) passed. The [focused trial](trial-new.py)
can check the 23 archive parts and startup lineage against existing
parent identities and compiler markers in a temporary directory. It
does not publish files or run a proof program. The full recovery also
requires the earlier receipt inputs. No kernel credit is granted by
either reconstruction. `full_port_complete=false`.

The [focused trial](trial-new.log) passed on the actual 23 parts.
The private reconstruction verified all twelve parent lists, plans,
new outputs and the 163 selected startup compiles against existing
external identities and markers. Run
`python3 -B -u verification/cloud/evidence/agua-startup-recovery-v1/trial-new.py`
to repeat it with these parents available. Earlier archives were
not extracted in this trial.
