# First interner result and worker replacement reads

## Source selection

The [comparison](comparison.json) extends the [earlier twelve drafts](../agua-worker-rule-nstr-selection-v1/README.md)
by eleven modules for one compiler diagnostic. All 4,025 entries shared
with the [112-target request](../agua-worker-call-audit-v1/README.md) matched
exactly. The [two planners](compare.py) agreed on the complete graph of
4,048 sources and 53,021 direct imports, including every source pin.
One incremental selection took 0.49 seconds against 6.58 for the full
parse. Both coqdep reports and actual compiler checks are still required.

The [worker draft](../../../../rocq/AguaLPendingTempReplacementOrdered.v)
reads replacement locals via the saved CLevels offset and length.
Initial table facts and physical list bounds at the reader sites
remain assumptions. The [reader draft](../../../../rocq/X64DriverRomStringReturn.v)
aims to specialize the first interner call to the string Eq, parent zero,
handle 67108864 and an updated heap. The machine outcome still permits
fuel exhaustion. Later calls and the rest of the checker are open.

The [independent byte inspection](inspect_pie.py) matched the archived
checker digest, loaded text digest, the entry and three exit locations,
the caller's return address, 126 instruction spans covering 655 bytes
and 26 signed branch and call targets. It also recomputed the two hash
values and the first probe slot. These [results](inspection.json) check
constants and layout. They establish no execution or theorem.

Run from the checkout with the pinned native inputs. Reconstruct the
compiler selection only in a fresh destination.

```sh
e=verification/cloud/evidence
d="$e/agua-worker-nstr-return-v1"
python3 -B "$d/inspect_pie.py" | cmp - "$d/inspection.json"
python3 -B "$d/compare.py"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
```

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
