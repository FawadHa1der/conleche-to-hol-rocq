(** Fuel-sensitive refinement used by the upstream inliner: target exhaustion
    makes no claim; every other error and successful value must correspond to
    an actual source execution. *)
From ConLeche Require Import AguaL AguaLDefAssignAgreement.
Import AguaL AguaLDefAssignAgreement.
Set Implicit Arguments.
Module AguaLInlineRef.
Definition Ref {A} (Q:A->state->state->Prop) (source target:result (A*state)) := match target with
| Error OutOfFuel=>True|Error err=>source=Error err
| Ok (a,t)=>exists s,source=Ok (a,s) /\ Q a s t end.
Lemma ref_related A (Q:A->state->state->Prop) source target : Related Q source target -> Ref Q source target.
Proof.
  destruct source as [[a s]|err],target as [[b t]|err']; cbn [Related Ref]; try contradiction.
  - intros [-> Rel]; exists s; auto.
  - intros ->; destruct err'; cbn [Ref]; auto.
Qed.
Lemma ref_weaken A (Q R:A->state->state->Prop) source target :
  (forall a s t,Q a s t -> R a s t) -> Ref Q source target -> Ref R source target.
Proof.
  intros Map Rel; destruct target as [[a t]|err]; [|destruct err; exact Rel].
  destruct Rel as [s [Run Post]]; exists s; split; [exact Run|apply Map; exact Post].
Qed.
Lemma ref_bind A B (Q:A->state->state->Prop) (R:B->state->state->Prop) source target
    (f g:A->state->result (B*state)) :
  Ref Q source target -> (forall a s t,Q a s t -> Ref R (f a s) (g a t)) ->
  Ref R (bind source (fun '(a,s)=>f a s)) (bind target (fun '(a,t)=>g a t)).
Proof.
  destruct target as [[a t]|err]; cbn [bind].
  - intros [s [Run Post]] Next; rewrite Run; cbn [bind]; apply Next; exact Post.
  - destruct err; cbn [Ref]; [auto| | |]; intros -> Next; reflexivity.
Qed.
Lemma ref_ok A (Q:A->state->state->Prop) a s t : Q a s t -> Ref Q (Ok (a,s)) (Ok (a,t)).
Proof. intro Post; exists s; auto. Qed.
Lemma ref_error A (Q:A->state->state->Prop) err : Ref Q (Error err) (Error err).
Proof. destruct err; cbn [Ref]; auto. Qed.
Print Assumptions ref_bind.
End AguaLInlineRef.
