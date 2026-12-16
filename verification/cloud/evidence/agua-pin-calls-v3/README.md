# Mapped main through modeled fallback and return

The [plan delta](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json).
The [compiler result](verify.json) covers 6,210 modules with 6,203
reuses, six successes and one source error. The [origin inspection](check-origins.log)
verified 6,209 successes.

AguaLELFBootTrace now explicitly selects AguaLELFBootImage.executable.
Its from_main and redirected theorems compiled. They link the mapped
main to a two-argument startup, the modeled service replies, a buffered
reader, the generated checker, the print request and the restored
caller. The general result requires a suitable service prefix. The
redirected witness uses two RETs and establishes no actual write.
It handles lengths up to 35,184,368,670,344 with the demo stack.
A reconstruction is used, with equality to the original image conditional
on its slices. External service implementations, process exit and full
source correspondence remain open.

In BootCalls a register-only memory lemma now prevents expansion of
the CALL state. In [v2](../agua-pin-calls-v2/README.md) the route
destruction, conversion and Qed took 63.911, 62.951 and 53.541 seconds.
The retry reports zero at the first operation, removes the explicit
conversion and records 0.039 seconds for Qed.

SliceWrites checks the call closure starting at check_a, so check_b's
bulk copy cannot enter that proof. SliceSingle derives the bounds for
five of the 25 cursor writers. ChildSource failed at line 65 because
ChildSites implies PinSites and an additional application is needed
to obtain GraphTargets.Sites. There is no recursive result.
`full_port_complete=false`.
