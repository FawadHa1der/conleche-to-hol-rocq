(** Successfully shifted syntax contains no return and only permits a bare
    break inside a loop. Its actual finite-fuel interpreter has exactly those
    control signals; a loop continuation cannot introduce a hidden exit. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLInlineShift.
Import ListNotations AguaL AguaLInlineShift.
Set Implicit Arguments.
Module AguaLInlineSignals.
Definition AllowedSignal inLoop r := r=Normal \/ (inLoop=true /\ r=Broke).
Definition AllowedContinuation o (k:stmt->state->result (signal*state)) :=
  forall c inLoop d s r t,shiftStmt o inLoop c=Some d -> k c s=Ok (r,t) -> AllowedSignal inLoop r.
Lemma allowed_normal inLoop : AllowedSignal inLoop Normal.
Proof. left; reflexivity. Qed.
Ltac atomic_signal Run :=
  repeat match type of Run with
  | context [bind ?r ?f] => destruct r; cbn [bind] in Run
  | context [if ?b then _ else _] => destruct b
  end; inversion Run; subst; apply allowed_normal.
Theorem step_allowed_signal p k o : AllowedContinuation o k ->
  forall c inLoop d s r t,shiftStmt o inLoop c=Some d -> step p k c s=Ok (r,t) -> AllowedSignal inLoop r.
Proof.
  intro K; induction c as [|x e|a i e|a i e|a IHa b IHb|condition a IHa b IHb|condition a IHa| |es|xs f args|e|g e|
    a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros inLoop target s r t Shift Run; cbn [shiftStmt] in Shift; try discriminate; cbn [step] in Run.
  - atomic_signal Run.
  - atomic_signal Run.
  - atomic_signal Run.
  - atomic_signal Run.
  - destruct (shiftStmt o inLoop a) as [aa|] eqn:SA; cbn [optionBind] in Shift; [|discriminate].
    destruct (shiftStmt o inLoop b) as [bb|] eqn:SB; cbn [option_map] in Shift; [|discriminate].
    destruct (step p k a s) as [[rr u]|err] eqn:RunA; cbn [bind] in Run; [|discriminate].
    destruct rr; [eapply IHb; eassumption|inversion Run; subst; eapply IHa; eassumption|].
    specialize (IHa _ _ _ _ _ SA RunA); destruct IHa as [IHa|[_ IHa]]; discriminate.
  - destruct (shiftStmt o inLoop a) as [aa|] eqn:SA; cbn [optionBind] in Shift; [|discriminate].
    destruct (shiftStmt o inLoop b) as [bb|] eqn:SB; cbn [option_map] in Shift; [|discriminate].
    destruct (evalC condition s) as [v|err]; cbn [bind] in Run; [destruct v|discriminate].
    + eapply IHa; eassumption.
    + eapply IHb; eassumption.
  - destruct (shiftStmt o true a) as [aa|] eqn:SA; cbn [option_map] in Shift; [|discriminate].
    destruct (evalC condition s) as [v|err]; cbn [bind] in Run; [destruct v|discriminate].
    + destruct (step p k a s) as [[rr u]|err] eqn:RunA; cbn [bind] in Run; [|discriminate].
      destruct rr.
      * assert (SW:shiftStmt o false (While condition a)=Some (While (shiftCond o condition) aa)).
        { cbn [shiftStmt]; rewrite SA; reflexivity. }
        specialize (K _ _ _ _ _ _ SW Run); destruct K as [->|[Bad _]]; [apply allowed_normal|discriminate].
      * inversion Run; subst; apply allowed_normal.
      * specialize (IHa _ _ _ _ _ SA RunA); destruct IHa as [IHa|[_ IHa]]; discriminate.
    + inversion Run; subst; apply allowed_normal.
  - destruct inLoop; [inversion Run; subst; right; auto|discriminate].
  - destruct (evalE e s); discriminate.
  - atomic_signal Run.
  - atomic_signal Run.
  - atomic_signal Run.
  - atomic_signal Run.
  - atomic_signal Run.
  - atomic_signal Run.
Qed.
Theorem exec_allowed_signal p fuel o : AllowedContinuation o (exec p fuel).
Proof.
  induction fuel as [|fuel IH].
  - intros c inLoop d s r t Shift Run; discriminate.
  - intros c inLoop d s r t Shift Run; cbn [exec] in Run; eapply step_allowed_signal; eassumption.
Qed.
Print Assumptions exec_allowed_signal.
End AguaLInlineSignals.
