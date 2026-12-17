# Installed recursor computation for a successful pass

These four drafts add six theorem candidates. All remain outside the
executed HOL catalogue. The [top theorem](source_anyfuel_actual_installed_recursion.ml)
retains the nine premises, seven witnesses and conclusions of the
literal successful-pass theorem. It adds a computation property of
the installed constant at a fitted tagged point. The inherited set
theory, previous installed state, mixed prefix provenance, name and
level checks, successful pass and generator run still require evidence.

The selected row and the call tag can differ. The row at index
`j` supplies the stored rules, major position and constant reading.
The first recursor for its class supplies the call tag for the graph,
minor and hypotheses. The proposed computation uses the predecessor
restriction of that graph at every decoding. The argument for
existence uses the fifth GraphRecKit field. Uniqueness of the
decoding would be too strong for the subsingleton case.

The local conditions are the row occurrence, prefix fit in the
constructor model and membership of the tagged point in the fitted
union. The model uses the substituted level map and an empty base.
The fitted indices are existential representatives. Relating the
full runtime history, source iota rules and declaration semantics
to these objects remains open.

## Sources and schedule

The [map](draft-source-map.json) pins the five upstream files at
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`. The relevant fields and
computation law are in `SetModel/GraphRec.lean` lines 174–197 and
261–275. The class and recursor choices are in
`Model/Inductives/GenRecAssembly.lean` lines 44–116. The source kit,
installed constants and final stage also use `ClassRecKit.lean`,
`GenRecRules.lean` and `GenRecFinal.lean`.

The [static traversal](closure.py) retains the previous 2,171 entries
and adds 247 existing project modules and four drafts. It accounts
for catalogue overlap. Starting with the projected state after row
1417, the proposed [sequence](stages.log) has 1,203 additional
sources. This count uses lexical dependencies. Implicit opens, runtime
dependencies, registration order and proof closure still require
separate checks. These modules belong to a different selection from
the original 1,758 mathematical sources.

1. Check the existing fitted-kit expansion with
   [the installed row](source_anyfuel_installed_row.ml) and
   [the decoded graph](source_anyfuel_fitted_graph_realized.ml).
   Their direct imports reach row 1128. The local graph theorem
   takes a fitted kit as a premise.
2. After the 87 row-tag prerequisites, check
   [the installed tag](source_anyfuel_installed_row_tag.ml).
3. Check the 880 input modules, 157 induction modules, 54 kit modules
   and 20 literal-state modules. The six special positivity modules
   need typed witnesses for two datatypes and five relations.
4. Check the top theorem against the actual earlier conclusions.
   All inherited temporary hypotheses must be discharged.

## Reproduce the source checks

Run the pinned Python from this directory in the Cloud checkout with
the upstream con-leche tree present.

```sh
python3 -B -m unittest -v test_drafts
python3 -B closure.py
python3 -B check_summary.py
```

The [34 tests](tests.log) include mutations of bindings, arguments,
indices and hypotheses. The [summary check](check_summary.py)
rebuilds the [17 fields](static-review.json), including all 194 explicit
arguments in 15 specializations. The quotation checker uses a pinned
projection of the row 1001 registry and seven modeled signatures.
It does not evaluate OCaml tactics or replay HOL. Confirm the
signatures against the actual registry before using them in a replay.

`proof_acceptance=false`, `full_port_complete=false`.
