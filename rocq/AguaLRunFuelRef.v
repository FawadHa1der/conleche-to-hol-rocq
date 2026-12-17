(** The same program run at greater depth keeps every success and
    every error except exhaustion. The smaller run is the target of
    RunRef, so its OutOfFuel branch places no restriction on the larger
    run. This includes errors under sequencing, loops and nested calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLInlineRun.
Import AguaL AguaLInlineRun.
Unset Implicit Arguments.
Module AguaLRunFuelRef.

Lemma bind_more A B (large small : result A) (f g : A -> result B) :
  RunRef large small -> (forall a, RunRef (f a) (g a)) ->
  RunRef (bind large f) (bind small g).
Proof.
  intros R K. destruct small as [a|err].
  - change (large = Ok a) in R. rewrite R. exact (K a).
  - destruct err; cbn [RunRef] in R; [exact I| | |]; rewrite R; reflexivity.
Qed.

Definition Deeper (large small : stmt -> state -> result (signal * state)) :=
  forall c s, RunRef (large c s) (small c s).

Lemma invoke_more p large small f vs s :
  Deeper large small ->
  RunRef (invoke p large f vs s) (invoke p small f vs s).
Proof.
  intro More. unfold invoke. destruct (lookup p f) as [fd|].
  - apply bind_more; [exact (More _ _)|]. intro r. apply run_ref_refl.
  - apply run_ref_refl.
Qed.

Lemma step_more p large small :
  Deeper large small -> Deeper (step p large) (step p small).
Proof.
  unfold Deeper. intro More. intro c.
  induction c as [|x e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IHa|
    |es|xs f es|e|g e|a t i e|da di sa si n|da di bs si n|x bs i e classes|a t i e];
    intro s; cbn [step]; try apply run_ref_refl.
  - apply bind_more; [apply IHa|]. intros [sig t].
    destruct sig; [apply IHb|apply run_ref_refl|apply run_ref_refl].
  - apply bind_more; [apply run_ref_refl|]. intros [|]; [apply IHa|apply IHb].
  - apply bind_more; [apply run_ref_refl|]. intros [|]; [|apply run_ref_refl].
    apply bind_more; [apply IHa|]. intros [sig t].
    destruct sig; [apply More|apply run_ref_refl|apply run_ref_refl].
  - apply bind_more; [apply run_ref_refl|]. intro vs.
    apply bind_more; [exact (invoke_more p large small f vs s More)|].
    intro r. apply run_ref_refl.
Qed.

Theorem exec_more p lo hi :
  (lo <= hi)%nat -> Deeper (exec p hi) (exec p lo).
Proof.
  revert hi. induction lo as [|lo IH]; intros hi Bound c s.
  - exact I.
  - destruct hi as [|hi]; [inversion Bound|].
    exact (step_more p (exec p hi) (exec p lo)
      (IH hi ltac:(lia)) c s).
Qed.

Theorem run_more p lo hi f vs m :
  (lo <= hi)%nat -> RunRef (run p hi f vs m) (run p lo f vs m).
Proof.
  intro Bound. unfold run. apply bind_more.
  - apply invoke_more. exact (exec_more p lo hi Bound).
  - intro r. apply run_ref_refl.
Qed.
End AguaLRunFuelRef.
