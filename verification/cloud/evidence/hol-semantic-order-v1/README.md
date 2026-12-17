# HOL source dependencies after row 602

The original catalog orders ML modules by compiler dependencies. A name in a
HOL quotation also requires its definition to have run before parsing. Both
historical recursor definitions at rows 603 and 612 need the same nine names.
The last one, source_fittedGraphKit, is registered in row 1128. The other two
deferred rows depend on earlier deferred modules.

| Original ID | Unit | Reason |
| --- | --- | --- |
| 603 | Source_container_generated_history | Nine later definitions |
| 604 | Source_container_recursor_history | Needs 603 |
| 606 | Source_container_history_state | Needs 604 |
| 612 | Source_generated_recursor_history | Nine later definitions |

Use the original order except for moving these four complete modules immediately
after row 1128 in the order shown. The earliest available catalog ID is chosen
at each step. Every other module retains its relative order. The resulting
graph is acyclic. This rule keeps the first 602 rows intact and restores a
contiguous original inventory at 1128. No source substitutions, placeholder
constants or preloaded definitions are needed for this ordering change.

| Initializer slots | Original catalog rows | Exports | Declarations |
| --- | --- | ---: | ---: |
| 603–711 | 605, 607–611, 613–715 | 326 | 17 |
| 712–997 | 716–1001 | 776 | 98 |
| 998–1128 | 1002–1128, 603, 604, 606, 612 | 261 | 16 |
| 603–1128 | All 526 source modules, once | 1363 | 131 |

## Reproduce from the checkout root

The [dependency report](semantic-report.json) reproduced exactly. All
[nine static regression tests](tests.log) passed. Run both checks from
the checkout root.

    python3 -B verification/cloud/hol_knot_semantic_order.py
    python3 -B verification/cloud/test_hol_knot_semantic_order.py -v

The source-only report verifies the catalog and all 1417 original source hashes,
including inversions of already recorded edits. It resolves additional names
in 318 provider files. It combines the 5581 catalog module edges with literal
HOL term and type references, including terms in tactics, to obtain 7639
distinct internal dependencies. The report pins the graph, both sets of nine
forward references, and a complete stable permutation. The source scanner is
lexical. It cannot prove well-typedness or solve a goal. Only the kernel and
the full audits can establish that the selected scripts work.

## Use in a successor

Obtain a canonical plan by running the established
hol_knot_inductive_sources.select on rows 603–1128 with the *catalog* prefix
through 602 and the authenticated non-knot providers. Confirm the original
bindings via source_bindings against hol-light. The canonical plan must
retain the full input set. The checker normalizes only the checkout prefix
when checking its hash.

For a replay that has loaded all rows through 715 except the four deferred
modules, the next possible window starts at slot 712. Pass the actual
authenticated registry, including controls, to select_window. The method
rejects reordered, missing, or prematurely inserted knot modules. Keep the
returned original IDs for source provenance and the immutable binding tables
for proof audit. Use execution_view only for observers that index a dense
sequence. Compile and initialize modules in the returned order. Continue
checking all original binding sites, staged bytes, HABS events, states,
witnesses, definitions, exports, registry inventories, and command evidence.
Do not report a contiguous catalog prefix greater than 602 while row 603 is
pending. No execution or component acceptance is performed by this tool.

## Other constraints found in the later sources

The graph has a separate registration clash at ID 1364. Row 74 already defines
source_indexBuild, and the later function has a different equation and type.
Only rows 1364 and 1366 use the later spelling in HOL quotations. The graph
distinguishes these identities to expose their dependencies. Before attempting
that segment, independently verify an injective renaming of the later HOL
symbol and every use, together with its inverse, type, equations, export
statements and unchanged earlier theorem associations.

Rows 1351–1353 and 1368 have nonstandard export layouts. Row 1368 includes
a generated prelude definition. The tail inventory and prelude controls
require separate kernel checks. No row is accepted by this analysis.

proof_acceptance=false, registry_credit=0, full_port_complete=false.
