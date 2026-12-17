# Follow level-list histories through rule promotion

Extend [the worker selection](../agua-worker-rules-audit-v5/README.md)
with one file containing seven nested modules. Each uses the same
6,219-module dependency closure or a subset. The [plans](comparison.json)
agree on the source and pin bytes for all 6,346 modules. This layout
pays for the large imports once and requests one assumption traversal.

The [checker](check_rule_histories.py) reconstructs the seven originals
from the [receipt](originals.json) and the candidate. Their source hashes
and 34,869 bytes of module bodies are preserved. Internal library imports
become references to earlier modules. The original external imports and
opens retain their order in each header. A single final command checks
all 44 declarations including all 27 previously requested names.
The logical library path changes and earlier imports accumulate, so this
source comparison cannot establish proof-term or name resolution identity.
Check the new compiler run, closed log and recursive kernel independently.

Run the [tests](tests.log) and replay from the repository root.

```sh
d=verification/cloud/evidence/agua-worker-rule-histories-v1
v=rocq/AguaLPendingRuleHistories.v
python3 -B "$d/test_rule_histories.py" "$d/originals.json" "$v"
python3 -B "$d/check_rule_histories.py" --reconstruct "$d/originals.json" "$v" | cmp - "$d/originals.json"
python3 -B "$d/compare.py"
```

The last theorem concerns actual successful calls to promote_rules,
under allocation bounds, source histories and a reached call site.
Deriving the earlier layout, the required producer histories and
preservation to the worker handoff remains open.

`proof_acceptance=false`, `full_port_complete=false`.
