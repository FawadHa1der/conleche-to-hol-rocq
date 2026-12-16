# Prepared workers, cursor writes and the bound-zero guard

This [plan](selection.log) adds 19 sources to the complete
[installation case selection](../agua-install-report-v1/README.md).
It is a draft. No compiler or recursive result covers the additions.

* The cursor proof follows all 25 writer bodies through the active and
  saved pool bounds. The remaining seven include the promotion arm and
  six parser writes, with loop prefixes and UTF-8 end checks. The
  modulus and GCD proofs use scratch being open at reached arithmetic
  calls. A zero divisor can return the original dividend offset.
* The worker proof derives absence of free variables in the pending
  value from parsing, including the built-in prelude and hoisting.
  A zero bound requires a read-only zero field or the saturated
  fallback with both memo clears. The meaning of those results,
  parameter and constant traversals and the core worker simulations
  still require proof.
* The mapped return keeps the original machine and service observations.
  The target supplies pool readiness without additional slice hypotheses.
  It retains the source installation failure alternative, the selected
  installation effects, worker calls and modeled service replies.

Use the following command to recover inputs for one diagnostic.
The [seven tests](plan-tests.log) and round trip cover plan integrity.
The compiler must recheck every source, dependency and object.

```sh
p=verification/cloud/evidence
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" \
  "$p/agua-worker-guard-v1/inputs" "$p/agua-worker-guard-v1/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```

`full_port_complete=false`.
