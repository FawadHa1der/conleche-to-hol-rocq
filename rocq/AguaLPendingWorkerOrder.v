(** Unwrap one successful check_value_group, retaining its exact
    operand flow, the common inner fuel and both staged heap endpoints.
    The two infer calls use the two handles decoded from the EREC row.
    The sort call normalizes the output of the first infer. Only the
    theorem branch executes a guard. The final comparison consumes the
    result of the second infer and the very same declared type. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLIwReset
  AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLPendingDecode
  AguaLPendingVisits AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLIwReset
  AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLPendingDecode
  AguaLPendingVisits AguaLPendingValueCalls AguaLPendingCoreCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerOrder.

Local Opaque AguaCheckerSourceProgram run exec invoke W U add payload iwResetMemory.
Local Notation P := AguaCheckerSourceProgram.

Record Flow := Steps {
  depth : nat;
  types : list word;
  inferred : mem;
  sorts : list word;
  normalized : mem;
  guarded : mem;
  bodies : list word;
  compared : mem;
  answers : list word
}.
Definition level f := payload (normalized f) (head_word (sorts f)).
Definition inner f := Datatypes.S (depth f).
Definition guard k v g group f :=
  if theorem_kind (vgKind group)
  then Guards k v g (value_word group) (level f) (normalized f) (guarded f)
  else guarded f = normalized f.
Definition Ordered k v g group m t f :=
  k = Datatypes.S (inner f) /\
  bound (W 200) (words m (tier0 1)) = true /\
  ld64 (iwResetMemory m) (tier0 136) (add g (W 4)) = Ok (type_word group) /\
  ld64 (iwResetMemory m) (tier0 136) (add g (W 5)) = Ok (value_word group) /\
  run P (inner f) "infer" [W 0;v;W 0;type_word group]
    (iwResetMemory m) = Ok (types f,inferred f) /\
  run P (depth f) "whnf" [W 0;v;W 0;head_word (types f)]
    (inferred f) = Ok (sorts f,normalized f) /\
  handleTagWord arenaTagTable (head_word (sorts f)) = W 2 /\
  (exists tag, ld64 (normalized f) (tier0 136) g = Ok tag /\
    decVK (Z.to_nat (U tag)) = Some (vgKind group)) /\
  guard k v g group f /\
  run P (inner f) "infer" [W 0;v;W 0;value_word group]
    (guarded f) = Ok (bodies f,compared f) /\
  run P (inner f) "defeq" [W 0;v;W 0;head_word (bodies f);type_word group]
    (compared f) = Ok (answers f,t) /\
  head_word (answers f) <> W 0.

Theorem trace k v g group m t :
  AguaLPendingValueCalls.Trace k v g group m t ->
  exists f, Ordered k v g group m t f.
Proof.
  intros (resetWords & ready & ty & mid & sorted & after & tag & guardedHeap &
    Reset & TypeWord & ValueWord & TypeCall & SortCall & Tag & Kind & Branch &
    value & compareHeap & equality & BodyCall & Compare & Nonzero).
  destruct (AguaLPendingCoreCalls.reset _ _ _ _ Reset) as (_ & Ready & Room). subst ready.
  destruct (three _ _ _ _ _ _ _ _ infer_code TypeCall) as
    (k1 & xs & Fuel1 & TypeAt & TyEq). subst ty.
  destruct (three _ _ _ _ _ _ _ _ sort_code SortCall) as
    (k2 & ys & Fuel2 & SortAt & SortedEq). subst sorted.
  destruct (sort_read _ _ _ _ _ _ SortAt) as (n & zs & Fuel & Whnf & Sort & SortEq). subst ys.
  destruct (three _ _ _ _ _ _ _ _ infer_code BodyCall) as
    (k3 & vs & Fuel3 & BodyAt & BodyEq). subst value.
  destruct (equal _ _ _ _ _ _ _ Compare) as (k4 & ws & Fuel4 & Equal & EqualEq). subst equality.
  rewrite Fuel in Fuel2. rewrite Fuel2 in Fuel1,Fuel3,Fuel4.
  injection Fuel1 as One. injection Fuel3 as Three. injection Fuel4 as Four.
  rewrite <- One in TypeAt. rewrite <- Three in BodyAt. rewrite <- Four in Equal.
  exists (Steps n xs mid zs after guardedHeap vs compareHeap ws).
  exact (conj Fuel2 (conj Room (conj TypeWord (conj ValueWord
    (conj TypeAt (conj Whnf (conj Sort (conj (ex_intro _ tag (conj Tag Kind))
    (conj Branch (conj BodyAt (conj Equal Nonzero))))))))))).
Qed.

Theorem visit m count last j pc v g k s t :
  Visit m count last j pc v g k s t ->
  exists f, Ordered k v g (vg pc) (heap s) (heap t) f.
Proof.
  intros (tag & start & middle & evs & entered & dvs & dropped &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Calls & _).
  exact (trace _ _ _ _ _ _ Calls).
Qed.
End AguaLPendingWorkerOrder.
Print Assumptions
  AguaLPendingWorkerOrder.trace
  AguaLPendingWorkerOrder.visit.
