(** A finite sequence of current-memory steps before any permitted exit.
    The no-stop check is at each input PC, including the first, and does
    not restrict the successor after the last step. This lets a later
    existential compiler trace be split on the very same choice stream. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64 X64NumericExecution X64ExecutionBound.
Import X64 X64NumericExecution X64ExecutionBound.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64NumericPrefix.

Definition Tick s t := All (eq t) (numericExecute s).
Inductive Prefix (stop : state -> Prop) : nat -> state -> state -> Prop :=
| prefix_done : forall s, Prefix stop 0 s s
| prefix_cons : forall n s t u, ~ stop s -> Tick s t -> Prefix stop n t u ->
    Prefix stop (Datatypes.S n) s u.

Lemma prefix_then stop i s t j u :
  Prefix stop i s t -> Prefix stop j t u -> Prefix stop (i+j) s u.
Proof.
  intros First. revert j u.
  induction First as [s|n s t z Away Step Tail IH]; intros j u Later.
  - exact Later.
  - exact (prefix_cons stop (n+j) s t u Away Step (IH j u Later)).
Qed.

Lemma tick_choice s t : Tick s t -> forall bits,
  exists rest, choose (numericExecute s) bits = Some (t,rest).
Proof.
  intros Step bits.
  destruct (proj1 (choose_spec (eq t) (numericExecute s)) Step bits)
    as [v [rest [Run At]]].
  subst v. exists rest. exact Run.
Qed.

Theorem run_prefix stop n s t :
  Prefix stop n s t -> forall bits, exists rest,
    drive numericExecute n s bits = Some (t,rest).
Proof.
  intros Path. induction Path as [s|n s t u Away Step Tail IH]; intro bits.
  - exists bits. reflexivity.
  - destruct (tick_choice s t Step bits) as [mid Run].
    cbn [drive]. rewrite Run. exact (IH mid).
Qed.

Theorem split_prefix stop n s t :
  Prefix stop n s t -> forall steps bits final rest,
  drive numericExecute steps s bits = Some (final,rest) -> stop final ->
  exists mid remaining, steps = n+remaining /\
    drive numericExecute n s bits = Some (t,mid) /\
    drive numericExecute remaining t mid = Some (final,rest).
Proof.
  intros Path. induction Path as [s|n s t u Away Step Tail IH];
    intros steps bits final rest Run At.
  - exists bits,steps. exact (conj eq_refl (conj eq_refl Run)).
  - destruct steps as [|k].
    + cbn [drive] in Run. injection Run as Same BitsEq. subst final. contradiction.
    + destruct (tick_choice s t Step bits) as [more First].
      cbn [drive] in Run. rewrite First in Run.
      destruct (IH k more final rest Run At) as [mid [remaining [Count [Head Last]]]].
      exists mid,remaining. split.
      * rewrite Count. reflexivity.
      * split; [cbn [drive]; rewrite First; exact Head |exact Last].
Qed.
End X64NumericPrefix.
Print Assumptions X64NumericPrefix.run_prefix.
Print Assumptions X64NumericPrefix.split_prefix.
