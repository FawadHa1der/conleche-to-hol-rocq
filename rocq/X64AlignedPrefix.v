(** Exact equality of effects at the visited states. This includes the
    addresses of accesses, and preserves the actual remaining choice
    stream at every split. A completed ABI trace need not be longer than
    the prefix unless its terminal is excluded from the visited PCs. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution.
Import X64Words X64 X64ExecutionBound X64NumericExecution.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64AlignedPrefix.
Local Opaque numericExecute.

Fixpoint Aligned (tick : state -> effect state) (visit : word -> Prop) (n:nat)
    (Q:state -> Prop) (s:state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
      visit (pc s) /\ numericExecute s = tick s /\
      All (Aligned tick visit k Q) (tick s)
  end.

Lemma aligned_then tick visit n k (P Q:state -> Prop) s :
  Aligned tick visit n P s ->
  (forall t, P t -> Aligned tick visit k Q t) ->
  Aligned tick visit (n+k) Q s.
Proof.
  intros First Next. revert s First. induction n as [|n IH]; intros s First.
  - exact (Next s First).
  - destruct First as [Here [Same Tail]]. split; [exact Here|].
    split; [exact Same|]. eapply All_mono; [exact IH|exact Tail].
Qed.

Theorem aligned_drive tick visit n Q s :
  Aligned tick visit n Q s -> forall bits, exists t rest,
    drive numericExecute n s bits = Some (t,rest) /\
    drive tick n s bits = Some (t,rest) /\ Q t.
Proof.
  revert s. induction n as [|n IH]; intros s Path bits.
  - exists s,bits. exact (conj eq_refl (conj eq_refl Path)).
  - destruct Path as [_ [Same Tail]].
    destruct (proj1 (choose_spec _ _) Tail bits) as (u & mid & Step & Later).
    destruct (IH u Later mid) as (t & rest & First & Second & Finish).
    exists t,rest. cbn [drive]. rewrite Same, Step. exact (conj First (conj Second Finish)).
Qed.

Theorem aligned_split tick visit n Q s :
  Aligned tick visit n Q s ->
  forall steps bits final rest,
    drive numericExecute steps s bits = Some (final,rest) ->
    (steps < n /\ visit (pc final) /\ drive tick steps s bits = Some (final,rest)) \/
    exists k t mid, steps = n+k /\
      drive numericExecute n s bits = Some (t,mid) /\
      drive tick n s bits = Some (t,mid) /\ Q t /\
      drive numericExecute k t mid = Some (final,rest).
Proof.
  revert s. induction n as [|n IH]; intros s Path steps bits final rest Run.
  - right. exists steps,s,bits. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. exact (conj Path Run).
  - destruct Path as [Here [Same Tail]]. destruct steps as [|steps].
    + cbn [drive] in Run. injection Run as A B. subst final rest.
      left. split; [lia|]. split; [exact Here|reflexivity].
    + destruct (proj1 (choose_spec _ _) Tail bits) as (u & more & Step & Later).
      cbn [drive] in Run. rewrite Same, Step in Run.
      destruct (IH u Later steps more final rest Run)
        as [[Short [At First]]|(k & t & mid & Count & Numeric & LocalRun & Done & Last)].
      * left. split; [lia|]. split; [exact At|]. cbn [drive]. rewrite Step. exact First.
      * right. exists k,t,mid. split; [lia|].
        cbn [drive]. rewrite Same, Step.
        exact (conj Numeric (conj LocalRun (conj Done Last))).
Qed.
End X64AlignedPrefix.
