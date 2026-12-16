# Forecast the fresh work before starting a Rocq build

[The planner](../../rocq_reuse_forecast.py) reads an exact full or
packed source selection, the installed toolchain and the ordered
Linux compiler origins. It invokes the incremental driver's receipt
selector with known dependency object hashes. It runs no compiler.

| Selection | Modules | Selectable | Fresh in one build | Fresh if each target starts from the same origins |
| --- | ---: | ---: | ---: | ---: |
| [Worker](main.json) | 1,793 | 1,762 | 31 | 78 |
| [Agua](agua.json) | 2,091 | 2,062 | 29 | 49 |

These are forecasts. The independent totals count shared dependencies
more than once. The selected builds already group targets. Both
forecasts have zero uncertain dependencies. Repeating the commands
produced identical reports, and [12 tests](tests.log) passed.

Run from the repository root with the recorded Linux origins restored.

```sh
cd verification/cloud
EV="$PWD/evidence"
N=/workspace/.proof-native

python3 -B rocq_reuse_forecast.py --profile main --prefix "$N/opam/conleche-linux" \
  --plan "$EV/main-stop-early-drain-v1/delta.json" \
  --base-plan "$EV/main-stop-selected-v2/plan.json" \
  --origin "$N/main-stop-install-drain-v1" --origin "$N/main-stop-race-v2"

python3 -B rocq_reuse_forecast.py --profile agua --prefix "$N/opam/conleche-linux" \
  --plan "$EV/agua-pending-prepared-group-v1/delta.json" \
  --base-plan "$EV/agua-elf-print-request-v1/plan.json" \
  --source-root "$N/linux-generated" --source-root "$N/checker-byte-groups-v1" \
  --source-root "$N/checker-link-segments-v3" --origin "$N/agua-elf-return-trace-v1"

python3 -B -m unittest -v test_rocq_reuse_forecast
```

Use `--target` to request a subset, `--source-pins` to check an
independent pin file, or `--details` for per-module receipt and object
hashes. A dependency needing fresh compilation can leave its consumers
conditional until the object is known. The budget counts each of these
once. An invalid matching receipt fails the forecast.

`minimal_roots` covers the requested graph. `profile_roots` also
respects frozen audit selections. Use the original targets and required
profiles for final audits. An unused origin in the supplied order can
still hold evidence referenced by a selected copy. Keep those archives.

The driver independently rechecks source identities, coqdep, origins,
resource policy, compiler runs and any requested kernel result.
No proof credit is assigned. `full_port_complete=false`.
