# Joint check for the worker and reader proofs

The [selection](selected.json) combines all 87 [previous targets](../agua-rows-audit-v1/README.md)
with the seven [new targets](../agua-ordered-effects-v8/README.md).
The two input sets overlap by 3,763 modules. All shared paths, source
digests and ordered lists of direct imports match. Each earlier target
list reaches its complete original dependency set in the joint plan.
This selects 94 targets, 7,032 modules and 94,739 direct imports.

The [93 tests](tests.log) include negative checks for changed imports,
source hashes, target omissions and reordered targets. Both new tests
exercise the existing recursive checker policy or the exact source graph.

From the repository root, reconstruct the [delta](delta.json) in a fresh
directory with the following command. Compare both SHA-256 digests to
the plan before use.

```sh
e=verification/cloud/evidence
d="$e/agua-effects-audit-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
sha256sum "$d"/inputs/*.json
```

The [start inspector](inspect-start.py) requires 6,868 objects from
the rows audit and 164 from the effects diagnostic, with original
compiler receipts and dependency hashes. The [finish inspector](inspect-finish.py)
requires a successful recursive run, exactly one visit to every selected
project library and four empty assumption categories. The selection
itself gives no new recursive result. `full_port_complete=false`.


The [forecast](forecast.json) checked 88,150 origin files and found
a complete compiler receipt for each selected module, with the exact
two origin counts above. The actual driver repeats the checks before
reuse and the recursive kernel still checks every selected library.

## First attempt refused before the kernel started

The driver rechecked and selected all 7,032 original compiles. The
[start check](inspect-start.log) matched 14,072 request inputs. As the
driver staged its inputs and verified the origins, effective headroom
went from [25,062,436,864 bytes](preflight.json) to 20,662,931,456
bytes. That was 1,885,646,848 bytes short of the 14 GiB cap plus
the 7 GiB reserve. No kernel process started.

The first [review](inspect-stop.py) incorrectly required the original
null failure value after refusal. The [revised review](inspect-stop-v2.py)
requires that initial state and the exact admission failure at the
end. It [checked](inspect-stop-v2.log) all six receipts. The [origin
review](check-origins.log) verified all compiler markers and 87,946 files.
The [archive](build.tar.gz) compared exactly, excluding object files
retained with the original compiles. The [retry](../agua-effects-audit-v2/README.md)
uses the same two original compiler sources and the identical graph.
