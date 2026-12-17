(** A successful inst_lp_core bypass keeps every stamp stale.
    The other arm consumes only the weak bound through lp_go,
    then the last successful ilpl_clear restores strict staleness.
    Both arms follow the emitted call sequence, including the
    separate ilpls_clear after the final ilpl_clear. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaCheckerSourceProgram
  AguaLPendingMemoStartInduction AguaLPendingMemoStartBounds AguaCheckerSourcePart024.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingMemoStartInduction AguaLPendingMemoStartBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoStartCore.
Local Notation P := AguaCheckerSourceProgram.

Definition selected name := String.eqb name "der_b" || String.eqb name "ilpls_clear".
Lemma selected_checked : Static selected blocked.
Proof. vm_compute. reflexivity. Qed.
Lemma code : lookup P "inst_lp_core" = Some AguaCheckerSourceFn0788.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Definition Transfer (A B : mem -> Prop) name :=
  forall k values s vs t, invoke P (exec P k) name values s = Ok (vs,t) ->
    A (heap s) -> B (heap t).
Definition Action (A B : mem -> Prop) c :=
  forall k s r t, step P (exec P k) c s = Ok (r,t) -> A (heap s) -> B (heap t).
Lemma strict name : selected name = true -> Transfer Stale Stale name.
Proof.
  intros Yes k values s vs t.
  assert (Never : Exceptional blocked Stale).
  { intros f fuel args a ws b No. discriminate No. }
  exact (invoke_safe selected blocked Stale name k values s vs t
    selected_checked retained Never Yes).
Qed.
Lemma through A B C outputs name args tail :
  Transfer A B name -> Action B C tail -> Action A C (Seq (Call outputs name args) tail).
Proof.
  intros Invoke Next k s sig t Run Before. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [First Rest]].
  destruct (bind_ok First) as [values [_ CallRun]].
  destruct (bind_ok CallRun) as [[vs post] [Called Done]].
  injection Done as Exit Last. subst flag mid.
  apply (Next k (setLocs post outputs vs) sig t Rest). rewrite setLocs_heap.
  exact (Invoke _ _ _ _ _ Called Before).
Qed.
Lemma broad outputs name args tail :
  allowed name = true -> Action Bounded Stale tail ->
  Action Bounded Stale (Seq (Call outputs name args) tail).
Proof.
  intros Yes Next.
  refine (through Bounded Bounded Stale _ _ _ _ _ Next).
  intros k values s vs t. exact (bounded name k values s vs t Yes).
Qed.
Lemma early test es tail :
  Action Bounded Stale tail -> Action Stale Stale (Seq (Ite test (Return es) Skip) tail).
Proof.
  intros Next k s sig t Run Before. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [First Rest]].
  destruct (bind_ok First) as [v [_ Chosen]]. destruct v.
  - destruct (bind_ok Chosen) as [xs [_ Done]].
    injection Done as Exit Last. subst flag mid.
    injection Rest as Signal Final. subst t. exact Before.
  - injection Chosen as Exit Last. subst flag mid.
    exact (Next k s sig t Rest (weaken _ Before)).
Qed.
Lemma finish es : Action Stale Stale (Return es).
Proof.
  intros k s sig t Run Before. cbn [step] in Run.
  destruct (bind_ok Run) as [xs [_ Done]]. injection Done as Signal Last.
  subst t. exact Before.
Qed.
Lemma body_safe : Action Stale Stale (body AguaCheckerSourceFn0788).
Proof.
  cbn [body AguaCheckerSourceFn0788].
  apply (through Stale Stale Stale);[apply strict;reflexivity|].
  apply early.
  do 7 (apply broad;[reflexivity|]).
  apply (through Bounded Stale Stale);[exact AguaLPendingMemoStartBounds.clear|].
  apply (through Stale Stale Stale);[apply strict;reflexivity|apply finish].
Qed.
Theorem core : Transfer Stale Stale "inst_lp_core".
Proof.
  intros k args s vs t Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (sig & last & Body & _ & Final).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. subst t.
  exact (body_safe _ _ _ _ Body).
Qed.
End AguaLPendingMemoStartCore.
