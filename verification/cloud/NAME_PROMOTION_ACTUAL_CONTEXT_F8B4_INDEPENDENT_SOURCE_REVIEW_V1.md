# Independent F8-B4 retained-source review, version 1

The exact frozen B4 source passes this independent source review. This is source
clearance only: no Rocq compiler, kernel, coqdep, HOL, native/x64 tool, runtime
artifact, current provider, process, proof lock, archive, or network was used.
Proof acceptance, execution authorization, recursive F8 completion, F9 completion,
and `full_port_complete` remain false. No author source or frozen map was edited.
No child agent or commit was created by this reviewer.

The candidate is `rocq/AguaLArenaNamePromotionActualContext.v`, SHA-256
`0e4f4aeb13161e9219cc1ba0368897985f13632536a1d1d1cefa6a25cf54eae4`:
233 lines, three source proof scripts, three unexecuted `Print Assumptions`
requests, and six record/theorem declarations. Its preparation is
`390c5323cf73d114fd8835f3fc7cc151acbef409a074b96992f1fae7fc614772`;
the author manifest is
`eead136a060be20130899daf5005769f5e4265d1545d18635f0f47b72238c6ae`.

## Exact initial context and code

`PNContext` is a transparent record with exactly eight fields: the original
eleven-clause `NPromotionWFAt`, numeric representability, string validity,
physical name stores, name string slices, pool well-formedness, physical typed
memo relation, and separate semantic memo soundness. Every field concerns the
initial store, rank, memory, and memo supplied to the context. The underlying
WF retains scratch consistency and the scratch-off clause; it does not introduce
freshness. The physical memo relation alone does not establish liveness or meaning.

`PNCode` has exactly 23 clauses: 21 explicit lookups and the number/string
`WordBases` obligations. The helper names, generated function numbers, nullary
33/34 slots, exact helper templates, and word constants match the reviewed F8
design. The `growth` argument is part of the concrete nullary push template;
it is not a semantic preservation callback. Some clauses concern later outer
and arm composition and are unused by an individual interner lemma. This is the
explicit shared code context approved by the design, not a claim to have proved
the outer recursive invocation.

`PNInternerPost` has exactly nine derived fields: the singleton encoded return,
unchanged locals, checked typed interning equation, full successor `PNContext`,
typed `NPromotionExtension`, persistent result, exact result view, `PoolSlKeep`,
and equality of the final and initial raw scratch-flag words. In particular the
same actual execution endpoints occur in the successful call and all physical
postconditions; no endpoint is selected separately.

## Actual-success derivation

All three theorem statements have the explicit code context, initial context,
and the corresponding concrete successful `invoke p (exec p totalFuel)` premise.
Number and string cases additionally require the supplied parent to be live and
persistent. The string case has an initial `StringQuery`. There is no final
context, chosen result/store, physical frame, recursive theorem, capacity-success
oracle, or callback premise in these public statements.

The scripts apply the frozen B1 `pi_nanon_persistent_memo_success`,
`pi_nnum_persistent_memo_success`, and `pi_nstr_persistent_memo_success`
companions. The typed result/store, original exact-success record, whole memo
frame, and successor physical relation all come from that actual success.
Explicit record projections retain the corresponding actual final heap, return,
locals, checked operation, name stores, slices, pool, slice preservation, and
saved flag. The projection parameter orders were compared with their retained
record declarations, including the string preparation `ready` state.

For each result, `n_promotion_checked_state` derives successor eleven-clause WF,
the typed extension, both overlays, persistence, and exact result view from the
initial context and checked interning equation. Anonymous view obligations are
trivial; the number case uses `word_number_fits num`; the string case extracts
payload validity from `proj1 (proj2 Query)`. `StringQuery` explicitly contains
live slice lifetime, valid payload, and the exact pool-word equation. The number
query remains exactly `NNumber parent (Z.to_nat (U num))`; this local theorem
does not assert a round trip for arbitrary unbounded natural payloads.

The extension retains old views, derived fields, scratch tables and typed flag,
old ranks, every finite denotation approximation, and canonical denotation.
Semantic memo soundness is derived separately using `name_memo_sound_checked`,
the initial soundness premise, the initial rank theorem extracted from WF, and
the same checked operation. It is not inferred from the physical memo frame.
All eight successor context fields are therefore derived. Raw flag equality
comes from composing the original success record's restored and saved values;
the pool slice frame is projected from the original success record.

## Finite source reconstruction

The independent checker verified 961 canonical, regular, single-link retained
repository inputs and rehashed them with file identities unchanged. It checked
the root design `360d2962…`, independent design `e15a1bc0…`, B1 root
`be762596…`, and B23 root `eb06d6d8…` anchors and their finite input maps. The
B23 independent input map and its recorded identities were also rechecked.

The complete875 dependency map is
`51b8c3c1fcc2de11d5bffa876712aba4b9698b0b8850217b4807149086d75fe8`.
All 874 old module rows are byte-value identical to the frozen complete874 map;
its order and targets are preserved as prefixes, with only B4 appended. Every
source hash, import list, prerequisite order, and the entire target reachability
closure was independently reconstructed: 875 modules, 8,696 local edges, and
40 targets. The current PersistentOps hash remains `7c53986f…`; older evidence
was not rewritten. The author's before/after source and control maps agree with
the retained files.

The import parser is the previously pinned independent B1 reviewer's nested
comment/string-aware parser. Only its `mask` and `imports` AST functions were
loaded; neither author preparation nor an author freezer/parser was executed.
Generated provenance labels were resolved exclusively through the four retained
F7 independent source snapshots. No actual generated-source path was opened.

Seven malformed dependency-map variants and eight weakened record/statement
variants were rejected, with two positive complete checks. The sole executed
checker attempt passed; its original stdout is retained. Before that first run,
an unexecuted draft edge-count literal was corrected from 8,695 to the independently
counted 8,696. No failed run or prior evidence was removed.

The accompanying source anchors contain exact line spans and whole-file and
excerpt hashes for the reviewed statements and supporting definitions. The
manifest binds the independent checker, check output, retained stdout, anchors,
this narrative, and the machine-readable review. Those records establish a
finite source review, not typechecking or proof validity. Actual compilation,
assumption inspection, kernel checking, recursive `pn_arm`/`promote_n` F8,
error/restoration and termination obligations, F9 reset, and complete Rocq/HOL/
actual x64 correspondence remain outside this clearance.
