# Successful child-site and mapped main compiler retry

The only change from [v3](../agua-pin-calls-v3/README.md) composes
ChildSites.sufficient with PinSites.sufficient. This discharges the
precise graph-sites implication in AguaLELFChildSource. The [delta](delta.json)
uses the same [request base](../agua-elf-request-rows-v1/plan.json).

The [archive comparison](verify.json) checked 12,469 files. All 6,210
modules compiled, with one fresh success and 6,209 reuses. The
[origin inspection](check-origins.log) hashed 75,994 files with no
missing markers. No recursive kernel check ran in this diagnostic.

The remaining source premises include actual child handles, installation
effects, bounds on reachable cursor writes, two arithmetic return cases,
the worker-call simulation and the source installation result. SliceSingle
can supply the cursor condition given the remaining 20 writer obligations.
The x64 startup and return theorems still use modeled service replies.
`full_port_complete=false`.
