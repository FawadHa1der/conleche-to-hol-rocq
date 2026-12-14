# All export comparisons passed, declaration 34 stopped the replay

The runtime produced all 146 ordered EXPECTED and EXPORT pairs. It produced
33 declaration pairs before refusing the type-variable set of
Source_hoist_walk.SOURCE_H_AT. It reached neither POSTAUDIT nor the independent
registry check. The failed log provides no stage 2 acceptance. The retained
prefix has 31,626 rows with SHA-256
`05e0d8148e7d67f6e1696bfe9f98502037efba6cbd00996cdb0961cb4ab4b3d1`.

The archive contains the raw command under
`hol-linux-stage2-single-v4/evidence/20261214T165917-e6790377e7d14ccf94a628873d42f5ee`.
Five comparisons reached CLOUD_HOL_TYPE_RENAME. The remaining two affected
quotations define source_hAt and source_hMark by recursion. Before each
definition, every occurrence shares a single free variable. After registration
the HOL parser assigns independent type instances to the occurrences of
each polymorphic constant. The two clauses can then have distinct element
types. Merging the type variables would invalidate the bijection check.

The repair in the next runner reconstructs declaration scope only for these two
heads. It restores parser visibility even on failure, logs the open parse,
requires exactly one free variable of the expected name and substitutes the
registered constant at the inferred type. Substitution must be reversible.
The Python comparison checks all three occurrences and the full registered
type, then compares against the same expected and kernel terms as before.
All seven one-to-one type renamings remain required. No accepted theorem,
source quotation, registered constant or definition has been edited.
