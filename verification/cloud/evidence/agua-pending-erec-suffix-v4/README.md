# Both return branches and the saved-register prologue

[This build](driver.log) compiled X64MainArgvReturn in 1.047 seconds
with a direct R15 projection and explicit arguments to the return-word
lemma. Both prologue modules also passed. On the source side the
physical bounds and the and_pin_ok guard compiled. The guard isolates
the remaining EREC writes to a named tag-6 block of kind 2.

The [resource stop](diagnostics.json) occurred in job_saves, when
converting the two concrete memory representations of the linked
image. The compiler exceeded 4 GiB after 36.9 seconds. The
[origin check](check-origins.log) verified 2,104 successful compiles
against 25,820 files. The eight missing markers include the stopped
module and all unattempted successors.

The [next selection](../agua-pending-erec-suffix-v5/delta.json) moves
that conversion to a lemma over arbitrary memory and addresses.
Reconstruct both selections using the [print request
plan](../agua-elf-print-request-v1/plan.json). All results here are
compile diagnostics only. `full_port_complete=false`.
