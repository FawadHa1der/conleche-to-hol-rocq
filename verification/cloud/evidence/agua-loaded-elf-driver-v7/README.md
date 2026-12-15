# Recursive check of the loaded checker

The source plan and pins are byte-identical to the [completed
compiler run](../agua-loaded-elf-driver-v6/README.md). The sole
target AguaLELFChecker has 1,333 project modules in its dependency
closure. The incremental runner must recheck the source, object and
compiler receipts before running coqchk with the reviewed agua-elf
profile. The profile allows 10,800 seconds and 8 GiB of sampled
process-group RSS with a 7 GiB reserve. A passing recursive check
still leaves the source correspondence open. `full_port_complete=false`.

## Cloud interruption

The last saved sample was at 18:31:47 UTC on 2026-12-15. The kernel
checker was running after 4,700.006 seconds. The connection then failed.
After the machine returned there was no running checker, terminal tool
return, kernel receipt or driver result. The kernel command log was empty.
No exit status, timeout, kernel pass or kernel rejection can be inferred.

The [preserved attempt](interrupted.tar.gz) includes all 46,242 samples,
five completed preliminary command receipts, the checker request and
the staged sources, controls and compilation records. It omits duplicate
`.vo` files, available from the [v6 compiler chain](../agua-loaded-elf-driver-v6/README.md).
The archive was compared with the workspace copy. [Compiler revalidation](check-origins.log)
checked 15,975 files and confirmed all 1,333 original compiles. The
[interruption inspection](inspect-interruption.log) verified all 2,673
requested inputs. The first inspection printed only the first two
lines to [interruption.log](interruption.log) before looking for the
timestamp at the wrong JSON level. The corrected script reads the
timestamp from the memory sample.

From the repository root with the original build present, run

```sh
d=verification/cloud/evidence/agua-loaded-elf-driver-v7
sha256sum -c "$d/interrupted.tar.gz.sha256"
python3 -B "$d/inspect_interrupted.py" | cmp - "$d/inspect-interruption.log"
```

A new recursive check must start in a fresh directory. The saved
compiler results can be reused after their usual checks. This
attempt contributes no kernel credit. `full_port_complete=false`.
