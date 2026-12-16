(** The actual ordered prefix reaches scratch_enter. Retain its fresh
    cursor and empty string tier through iw_reset and the first infer. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLEnvPromoteCv AguaLIwReset
  AguaLPendingDecode AguaLPendingVisits AguaLPendingWorkerOrder AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingCoreCalls AguaLPendingPoolHistory AguaLPendingWorkerPoolEntry.
Import ListNotations X64Words AguaL AguaLEnvPromoteCv AguaLIwReset
  AguaLPendingDecode AguaLPendingVisits AguaLPendingWorkerOrder AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolVisit.
Local Notation P := AguaCheckerSourceProgram.

Module E := AguaLPendingWorkerPoolEntry.
Module H := AguaLPendingPoolHistory.

Local Opaque AguaCheckerSourceProgram exec invoke run W U iwResetMemory.

Lemma advance k f args m values t :
  E.node f -> E.Entry m -> run P k f args m = Ok (values,t) -> E.Entry t.
Proof.
  intros Root Start Run.
  exact (E.worker k f args (State m (localsInit [])) values (State t (localsInit []))
    Root Start (from_run _ _ _ _ _ _ Run)).
Qed.

Lemma reset : E.node "iw_reset".
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem visit m count last j pc v g k s t :
  Ready m -> Visit m count last j pc v g k s t ->
  E.Entry (iwResetMemory (heap s)).
Proof.
  intros Before (tag & start & middle & evs & entered & dvs & dropped &
    Header & Prefix & Check & Enter & First & Third & Place & Vis & Records & Pool &
    Decode & Worker & Calls & Tail).
  destruct Calls as (resetWords & ready & ty & mid & sorted & after & kind & guardedHeap &
    Reset & More).
  pose proof (H.ordered _ _ _ _ _ Prefix (H.pending _ _ Before)) as Prior.
  pose proof (E.enter (Datatypes.S k) (State (heap start) (localsInit [W (Z.of_nat j);tag]))
    evs entered Prior Enter) as Fresh.
  destruct (AguaLPendingCoreCalls.reset _ _ _ _ Reset) as [_ [Same _]]. subst ready.
  refine (advance _ _ _ _ _ _ reset _ Reset).
  rewrite Place. exact Fresh.
Qed.

Theorem both m count last j pc v g k s t f :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  E.Entry (iwResetMemory (heap s)) /\ E.Entry (inferred f).
Proof.
  intros Before Event (_ & _ & _ & _ & First & Rest).
  pose proof (visit _ _ _ _ _ _ _ _ _ _ Before Event) as Start.
  exact (conj Start (advance _ _ _ _ _ _ (proj1 E.roots) Start First)).
Qed.
End AguaLPendingWorkerPoolVisit.
