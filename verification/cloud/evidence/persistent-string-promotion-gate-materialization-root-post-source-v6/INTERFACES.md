# Root gate-writer helper V6 source recipe

This directory contains an inert source generator, one current-plan function
fragment, and owned in-memory fictional tests. It does not issue a root request,
read a selected payload map, prepare or capture inputs, scan processes, write a
gate, run a post review, dispatch the guard, or compile a proof. All generated
templates retain `execution_authorization=false` and `full_port_complete=false`.

The baseline is the immutable gate-materialization-root-launch-v5 helper set.
The generated destination is gate-materialization-root-launch-v6. No old source,
migration, guard, source review, command collection or actual evidence is changed.

## Staged source generation

`build-source.py post PARAMETERS.json` requires five completed descriptors:
writer V3 source, writer V3 root source review, writer command template, V11 guard
command template, and writer terminal contract. Each has a fixed absolute path.
The generator hashes those finite metadata files and requires the real root
writer review to pass and bind the exact writer source. It emits only:

- `review-writer.py`
- `post-command-template.json`
- `build-post-request.py`
- `post-source-conservation.json`

`build-source.py issue PARAMETERS.json` additionally depends on the completed
capture root actual acceptance V6. It requires the root request template, writer
command template, writer root source review and capture acceptance descriptors.
It emits only `issue-request.py` and `issue-source-conservation.json`. This stage
cannot run while the capture acceptance is unresolved. The generated helper
still takes the same five runtime arguments: actual capsule SHA, actual boundary
report SHA, actual boundary acceptance SHA, capsule input count and stat bytes.
Generation does not execute that helper.

The parameter template has all seven descriptors explicitly null. A stage rejects
any required null descriptor before producing files. Real descriptor completion
does not grant runtime authorization. The post stage deliberately does not pin a
future root post-helper review: the generated build-post helper accepts that
review SHA as its existing runtime argument, preserving an acyclic review order.
Both stages use exclusive new source-file writes.

## Exact source deltas

The post helper changes ten module assignments to new source/review/generation
paths and exact source hashes. Of its 26 definitions, only `current_base` changes;
the other 25, including full journal, absolute file identity and ancestor checks,
terminal validation, gate derivation, late issuance and freshness checks, retain
the original AST. Every other module statement also retains its original AST.

`current_base` requires the exact V11 migration SHA
`acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f`.
It selects exactly one unchanged `v10_current_plan` definition. It verifies that
the function contains exactly one V5 recipe schema literal and that this literal
is the right operand of the exact `recipe['schema'] == ...` comparison. It changes
only that literal to V6 and executes only the selected pure function. Original
diagnostic strings remain unchanged. No migration IO or other migration
definition is executed. The metadata reader remains the original strict reader.

The fictional tests verify that this direct projection from the original
historical plan equals the V11 core's V5 prior projection followed by the V6
projection. The seven current fields are overwritten in either route; producer,
original certificate, 577/117 partition, resource contract, predecessor and all
unrelated fields remain identical. Non-V6 schemas, changed origin/resource
values, mismatched recipe aliases, changed source descriptors, ambiguous
function selections and broadened schema-comparison shapes are rejected.

The post command template changes only source path and duplicated source SHA in
argv slots 5/6/7. Its exact loader, interpreter and two late collection/request
hash arguments remain unchanged. The build-post source has only the enumerated
new path/hash literals. The issue source has only the enumerated generation and
review/template/actual-acceptance literals; its three functions, stat checks,
resource limits, argument count, exact 15-field request, existing parameter
binding schema and exclusive writes remain unchanged.

## Fresh route

- Prepared bindings: `persistent-string-promotion-boundary-bindings-v6`.
- Capture attempt and capture root tool collection: V7.
- Capture root actual acceptance: V6.
- Gate-writer source/root source review: V3.
- Gate-writer attempt, request, root launch, post and actual acceptance: V6.
- Final boundary capsule, independent review and actual acceptance: V6.

Future capture/boundary/collection/request hashes are never replaced with a prior
attempt's hashes. No new prepared-history hash is inferred from retained root
history `4e6cd61d…`; the original prepared-history constructor is unchanged.
