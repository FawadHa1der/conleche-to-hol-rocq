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
