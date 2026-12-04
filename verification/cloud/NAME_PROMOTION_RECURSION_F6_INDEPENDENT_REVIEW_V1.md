# Independent source review of F6 typed name recursion

The four new modules are mathematically consistent with the frozen recursive
design and F5's source-only authorization. I found no source-level mathematical
or scope blocker. This review does not establish Rocq elaboration, tactic
execution, guardedness acceptance, dependency-tool agreement, kernel checking,
closed assumptions or an actual upstream/physical correspondence. F7–F9 remain
gated, and every execution/acceptance/completion flag stays false.

I read all 482 lines and all 22 proof scripts in
`AguaLArenaTypedNamePromotionMeaning`, `AguaLArenaTypedNamePromotionExtension`,
`AguaLArenaTypedNamePromotionChecked` and `AguaLArenaTypedNamePromotionSuccess`.
I also read the critical memo codec/soundness, eleven-clause promotion WF,
persistent checked interner and WF proof, fixed-fuel/canonical denotation
transport, rank unfolding/live-name lemmas, and numeric/string overlay
definitions and preservation lemmas. The source auditor independently checks
the exact frozen declarations and all 22 `Print Assumptions` targets; it does
not interpret those targets as completed assumption audits.

## Computation and source order

The concrete evaluator first matches the natural fuel. Zero produces `None`
even for a persistent input or a memo hit. At a successor, persistence is tested
before the memo. A scratch memo hit returns the old memo and store before any
view access. Only a scratch miss reads the view. Anonymous calls the checked
interner directly; it therefore has no child fuel requirement and can succeed
with zero remaining fuel. String and number recurse exactly once on their
parent at the single predecessor fuel. Each branch passes the recursive memo
and successor store to the finishing interner and retains its original payload.

Successful finishing uses the concrete `nPersistentInternChecked` result and
pointwise `namePromotionMemoBind` on the original input handle. The bind uses
explicit handle equality and overwrites that key, preserving all other keys;
there is no insert-if-absent or presumed physical second-probe-miss shortcut.
There is no functional-extensionality premise. Persistent interning looks only
in the persistent table; a capacity test occurs only after its miss.

I compared the evaluator and finish definitions with the exact pinned
`ConRon/Arena/Promote.lean:88–105` passage, including both recursive calls and
the final insertion into the returned recursive memo. The independent ordered
source check agrees with the author's seven-case audit. This is textual
correspondence for the name component. An `option` forgets source error
identity; the model does not represent the other three memo maps or the full
`AState`. Its natural fuel is not asserted equal to physical interpreter fuel.

## Public theorem and induction

`n_promote_checked_success` requires initial `NPromotionWFAt`, both explicit
representation overlays, initial `NamePromotionMemoSound`, a live input and
the concrete evaluator's successful result. It accepts no supplied recursive
result, child liveness conclusion, final WF, final meaning, guessed store,
endpoint frame or public callback. Its induction is on the evaluator fuel.

The persistent branch uses initial input liveness; the computation itself does
not validate persistent rows. The memo-hit branch obtains live persistent
result and canonical equality from the explicit initial soundness predicate,
not from bounded words or the physical memo relation. Requiring initial
soundness is substantive and correctly exposed.

For a string/number miss, the original WF child clause supplies parent liveness.
The induction hypothesis constructs the child postcondition in the concrete
recursive successor store. It supplies the existential intermediate rank,
eleven-clause WF, overlays, memo soundness and live persistent promoted parent.
The rebuilt query is then valid and persistent. Its unchanged string payload is
valid by the original store/view and string overlay; its exact natural number
fits by the original store/view and numeric overlay. No modulo replacement or
parent-handle identity is assumed.

Each final checked interner derives another rank using `nPersistentInternRank`.
The old persistent-WF theorem constructs all eleven clauses, including both
cons tables and scratch-off emptiness; it omits only freshness as intended.
The hit branch retains the rank. The append branch retains every old live rank,
including scratch ranks, and assigns the fresh persistent node the old
persistent count. There is no assertion of WF for a flag-cleared intermediate
image and no reset/drop operation in this recursion.

## Meaning and memo preservation

`NPromotionExtension` records old views, old derived words, typed scratch tables,
scratch mode, old live ranks, every fixed-fuel denotation, and canonical
denotation. Reflexivity and composition use the derived old-live preservation.
The concrete checked-step instance invokes the existing checked-interner
preservation lemmas. Fixed-fuel transport recurses through old views and child
liveness. Canonical transport uses old rank bounds after the node count grows;
it does not equate the two canonical fuel values by reflexivity.

The local rebuilt-node lemmas legitimately accept a parent meaning equality.
The public theorem constructs that equality: child induction yields the
intermediate promoted-parent meaning, and the final interner's old-live
transport preserves it. `n_denote_unfold` on the respective before/after ranks
then establishes the rebuilt node's canonical equality. Original and promoted
parents, and hence immediate views, may differ.

For each finishing branch, the recursive/initial memo is first transported
through the actual checked interner. Original-key liveness and canonical
meaning are transported through the composed extension. The newly constructed
result supplies the sound entry, after which pointwise overriding bind proves
soundness of the returned memo. No recursive-empty-memo shortcut is used.
The empty-memo corollary derives only logical initial soundness; it is not an
epoch-clear or physical empty-map theorem. The final common-`Some name`
corollary obtains non-`None` initial meaning from rank plus liveness, then uses
the derived result equality.

## Frozen plan and historical exceptions

The independent source audit passed 43 checks and rehashed 1,092 unique pinned
source/control paths before and after. It covers all 1,063 inherited F5 root
inputs and 1,071 author-bound controls. All 865 current source rows and their
8,505 local import edges agree with a separately parsed, exact topological
target closure. The corrected 861 rows/order/targets are unchanged before the
four new modules, and every pin agrees with its row and source bytes.

The original 694/696/739/751/855/861 control files remain unchanged. I compared
nine historical plans, including the existing 694 v2/v3 and 855 v2 successors.
The two approved baseline repairs are exact single byte replacements against
the retained historical snapshots: the explicit `handle NameKind` binder in
`NameLiveSliceFrame`, and explicit `n_at_new_absent` arguments with its existing
freshness proof in `TypedNamePersistentOps`. Only the latter hash differs from
old 861 F5; the former was already incorporated there. No other row, import,
target or order change is hidden in the successor. The 694 v3 plan has neither
remaining source delta. This source comparison does not certify either repair's
actual compilation or reinterpret any recorded failed build as success.

## Open gates

Actual coqdep, Rocq compilation, recursive kernel and assumption checks remain
pending. The F6 source packet establishes no actual Fn1347/Fn1307 execution,
saved-local or pool transport, second physical memo probe, actual put branch,
physical memo representation, epoch clear, or synchronized four-store frame.
It establishes no success/termination/capacity theorem and no exact AM/error
identity, native x64/ABI/ISA endpoint, HOL result or final audit. These are
separate acceptance gates; they are not defects concealed by this review.

Only finite pinned source paths and source-review records were read. External
reads were the explicitly named upstream `.lean` files and generated `.v`
source files in the frozen maps. No directory walk, live build/object/tool
prefix read, process scan, proof-tool execution, lock, archive or commit occurred.
Only new independent review/evidence files were written.
