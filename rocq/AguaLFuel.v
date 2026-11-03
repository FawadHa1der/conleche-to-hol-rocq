(** Success of the complete L interpreter is stable under increasing fuel.
    This proves the Kleene-iteration property across every statement form,
    including nested loops and calls with restored caller locals. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL.
Import AguaL.
Set Implicit Arguments.
Module AguaLFuel.
Definition Extends (k k' : stmt -> state -> result (signal * state)) :=
  forall c s r, k c s = Ok r -> k' c s = Ok r.
Lemma invoke_extends p k k' : Extends k k' ->
  forall f vs s r, invoke p k f vs s = Ok r -> invoke p k' f vs s = Ok r.
Proof.
  intros H f vs s r E. unfold invoke in *.
  destruct (lookup p f) as [fd|]; [|discriminate].
  destruct (k (body fd) (State (heap s) (localsInit vs))) as [[sig t]|err] eqn:K;
    cbn [bind] in E; [|discriminate].
  rewrite (H _ _ _ K). exact E.
Qed.
Theorem step_extends p k k' : Extends k k' -> Extends (step p k) (step p k').
Proof.
  intros H c. induction c as [|x e|a i e|a i e|c1 IHc1 c2 IHc2|b c1 IHc1 c2 IHc2|b c IHc|
    |es|xs f es|e|g e|a t i e|da di sa si n|da di bs si n|x bs i e classes|a t i e];
    intros initial output E; cbn [step] in *; try exact E.
  - destruct (step p k c1 initial) as [[sig t]|err] eqn:K; cbn [bind] in E; [|discriminate].
    rewrite (IHc1 _ _ K). cbn [bind]. destruct sig; try exact E. apply IHc2; exact E.
  - destruct (evalC b initial) as [condition|err]; cbn [bind] in *; [|discriminate].
    destruct condition; [apply IHc1|apply IHc2]; exact E.
  - destruct (evalC b initial) as [condition|err]; cbn [bind] in *; [|discriminate].
    destruct condition; [|exact E].
    destruct (step p k c initial) as [[sig t]|err] eqn:K; cbn [bind] in E; [|discriminate].
    rewrite (IHc _ _ K). cbn [bind]. destruct sig; try exact E. eapply H; exact E.
  - destruct (evalArgs es initial) as [vs|err]; cbn [bind] in *; [|discriminate].
    destruct (invoke p k f vs initial) as [[rs t]|err] eqn:K; cbn [bind] in E; [|discriminate].
    rewrite (@invoke_extends p k k' H f vs initial (rs,t) K). exact E.
Qed.
Theorem exec_success_succ p n c s r : exec p n c s = Ok r -> exec p (S n) c s = Ok r.
Proof.
  revert c s r; induction n as [|n IH]; intros c s r E; [discriminate|].
  exact (@step_extends p (exec p n) (exec p (S n)) IH c s r E).
Qed.
Theorem exec_success_more p n m c s r : n <= m -> exec p n c s = Ok r -> exec p m c s = Ok r.
Proof.
  intros H E. induction H; [exact E|]. apply exec_success_succ; exact IHle.
Qed.
Print Assumptions exec_success_more.
End AguaLFuel.
