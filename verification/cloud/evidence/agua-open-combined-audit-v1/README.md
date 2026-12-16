# Open-scratch worker, pin lookup and x64 return audit

The [joint compiler run](../agua-open-combined-v2/README.md) supplied all
6,204 objects. The [delta](delta.json) uses the
[request plan](../agua-elf-request-rows-v1/plan.json) as its base.
The [selection](selected.json) fixes 71 targets, 81,157 direct imports
and the source closure digest. The [preflight](preflight.json) checks the
objects' byte total, live source pins and memory before launch.
All [77 driver tests](tests.log) passed.

The [launch](launch-tool-return.json) runs recursive `coqchk -o` with
a six-hour limit, 14 GiB RSS cap and 7 GiB reserve. The
[request inspection](inspect-start.log) checked 12,416 inputs including
every source and object, the original compiler identities and the
exact command. The 6,199-module open-worker selection and 506-module
x64 read selection are unchanged. Of the 6,002 ordered inputs, 53
changed for this audit. The kernel must revisit the whole closure.

A launch, passing preflight or intermediate progress gives no kernel
credit. Even successful recursive checking would leave the real
installation, worker execution, resources, service effects, process exit,
parallel path and full source correspondence open.
`full_port_complete=false`.

## Stopped on the memory reserve

The driver exited 1. The monitor sent SIGTERM to the checker after
512.524 seconds at 7,514,669,056 bytes of measured headroom, 1,523,712
bytes below the 7 GiB reserve. Peak sampled RSS was 7,474,434,048 bytes.
The [stop inspection](inspect-stop-v3.log) rechecked the complete launch,
command, original object markers, all 4,827 samples, process identity and
actual evidence hashes. A stopped job has a failure reason and no
final-memory observation. The first two inspection logs end after input
verification because their checks assumed a success receipt shape.
The [two checkpoints](inspect-prefixes.log) matched the original logs.
The driver had reused all objects. The kernel began 645 project
libraries through AguaCheckerInlineBatch056. It issued no context summary.

[Build archive](build.tar.gz) omits reusable .vo files and was compared
with the stopped build. The [checksum](build.tar.gz.sha256) covers it.
The 6,002-module ordered check remains the latest larger successful
recursive run. This attempt earns no kernel or correspondence credit.
