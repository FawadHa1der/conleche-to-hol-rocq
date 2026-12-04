# F8-B1 actual persistent interner memo frames

This additive source candidate contains three companion theorems in
`AguaLArenaNamePromotionInternerMemo.v`. Each takes the original initial
invariants and exact helper lookups, an initially represented memo146, and an
actual successful `pi_nanon`, `pi_nnum` or `pi_nstr` invocation. It returns the
unchanged existing success record, a derived whole-call `MemoFrame` at
schema146/control140, and representation of the same logical memo after the call.

Anonymous and number proofs obtain the actual constructor frame from their
success record and compose clear, constructor and arbitrary-word restore frames.
String first obtains the exact original success record. Its retained copy
preparation supplies the actual PoolCopyFrame, ready NameStores/slices/query and
low offset. The retained bracket supplies the actual cleared `intern_nstr`
invocation; the proof applies `string_actual_typed` to that same execution to
recover its omitted ConstructorFrame. The resulting chain is copy, clear,
constructor, restore. It supplies no chosen endpoint or final frame as a premise
and asserts no well-formedness of the temporary flag-cleared store.

The logical memo may be nonempty. This result preserves its physical
representation across interning; semantic memo soundness after a typed append
is deliberately the existing F4 checked-store lemma, to be composed in F8-B4.
No recursive `promote_n` theorem, source/error totality, reset, four-store frame,
byte/global frame, native/HOL/x64 correspondence or proof acceptance is claimed.
The public parent liveness/persistence requirements in number/string are the
existing interner interface; F8's simultaneous proof must derive them from the
actual child call, not retain them as a guessed recursive endpoint.

The complete successor source map contains the old F7 closure plus this module.
Only the previously authorized PersistentOps proof hash changes among old rows,
from805e to7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349.
The old F7 plans, result records and sources are untouched. Four generated source
paths remain their original provenance labels in the future plan; this
source-only preparation checks exact retained repository snapshots against
those expected hashes, not live generated paths. An actual future job must
recheck its selected current source bytes and authoritative coqdep graph.

Lexical/import/delimiter checks and source inspection are not Rocq elaboration
or kernel checks. This packet is frozen for independent and root source review;
compiler/kernel/audit acceptance, F9 authorization and full-port completion are
all false.
