# Fitted-tag recursor representative: source-only implementation

`hol-light/source_fitted_tag_recursor_representative.ml` implements the exact
statement proposed in `hol-graphrec-tag-return-statement-v1.txt` and approved
in `hol-graphrec-tag-return-root-design-review-v1.json`. The new source exports
one theorem candidate, `SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE`.

For a member of the concrete fitted union at the selected class tag, it
extracts an index-list representative from the ordinary class union, identifies
the outer tag and major, and transports the resulting stored fit and carrier
membership through `SOURCE_STORED_RECURSOR_INPUT_RETURN`. It derives the
prefix/index lengths and specializes `SOURCE_GRAPH_RECURSOR_VALUE_APP` to the
same original tagged point. Only the outer Kuratowski tag is injective; the
packed index tuple is not assumed injective and no uniqueness is concluded.

The model, generated-type grading, prefix fit, former, arity, frozen-name and
selected-class metadata remain explicit, including
`cv_lparams cv = source_lfpLparams D`. This equality is not inferred from
former entry. No kit, fifth-law, recursive endpoint or fuel-bound premise is
added. The selected actual pass must still discharge the metadata at its own
witnesses. There is no fixed-fuel-to-unrestricted inference.

The new file explicitly opens every module that owns a non-core theorem value
used in its tactic body. The preparation check records all 15 value owners.
HOL core syntax, tactics and standard list/arithmetic theorems still require
the separately reconstructed core namespace in a future compilation recipe.
Explicit opens in one OCaml unit do not repair dependencies of another unit.
In particular, the frozen `source_recursor_stored_return.ml` is unchanged;
its existing review records additional compile namespaces needed for
`SOURCE_SPINE_FIT_LENGTH`, `SOURCE_READ_FIELDS_LENGTH` and `SOURCE_GRADEDTY`
from `Source_hole_spines`, `Source_hole_telescope` and `Source_context`.
Its future compile scope must handle those dependencies explicitly.

The new source map appends one node to the previous 2,159-node conservative
map, preserving every earlier row, order, target, source hash and historical
baseline name. The 441 baseline names remain historical references, not
freshly reconstructed objects. This map supplies neither compile commands
nor runtime limits and does not authorize execution.

The source checks establish exact statement bytes, local export structure,
explicit theorem-owner coverage, preserved source hashes and conservative
dependency order. They do not elaborate ML, parse the quoted HOL term,
execute tactics or certify a proof. This source and its stored-return
predecessor require fresh compilation, closed-export and axiom/state audits.
Whole unrestricted domains, decoded/predecessor transport, five-law
GraphRecKit assembly at actual pass witnesses, installed recursion and the
full declaration/history-fold correspondence remain open.

`proof_acceptance=false`, `full_port_complete=false` and
`execution_authorization=false` throughout this source-only artifact.
