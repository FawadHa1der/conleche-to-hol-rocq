(** Ordinary calls not selected for inlining use the recursive program
    refinement at one lower target fuel and restore their caller's locals. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLInlineBounds AguaLInlineLowerState AguaLInlineRef.
Import ListNotations AguaL AguaLInlineBounds AguaLInlineLowerState AguaLInlineRef.
Set Implicit Arguments.
Module AguaLInlineCallRef.
Definition CallRel p q n f := match lookup p f with
| None=>lookup q f=None
| Some fd=>exists gd,lookup q f=Some gd /\ nparams gd=nparams fd /\ forall s,
    Ref (fun _ u v=>heap u=heap v) (exec p (Datatypes.S n) (body fd) s) (exec q n (body gd) s) end.
Lemma call_step_lookup p k f fd xs args s : lookup p f=Some fd ->
  step p k (Call xs f args) s=bind (evalArgs args s) (fun vs=>
    bind (k (body fd) (State (heap s) (localsInit vs))) (fun '(r,u)=>
      Ok (Normal,setLocs (State (heap u) (locals s)) xs (retVal r)))).
Proof.
  intro Lookup; cbn [step]; destruct (evalArgs args s); cbn [bind]; [|reflexivity].
  unfold invoke; rewrite Lookup; destruct (k (body fd) (State (heap s) (localsInit l))) as [[r u]|err]; reflexivity.
Qed.
Theorem ordinary_call_ref p q n o xs f args s t : CallRel p q n f -> argsBound args<=o -> Below o s t ->
  Ref (fun _=>Below o) (step p (exec p (Datatypes.S n)) (Call xs f args) s) (step q (exec q n) (Call xs f args) t).
Proof.
  intros Calls Bound Rel; unfold CallRel in Calls; destruct (lookup p f) as [fd|] eqn:Source.
  - destruct Calls as [gd [Target [Arity Bodies]]].
    rewrite (@call_step_lookup p (exec p (Datatypes.S n)) f fd xs args s Source),
      (@call_step_lookup q (exec q n) f gd xs args t Target),(@args_below_correct args o s t Bound Rel),(proj1 Rel).
    destruct (evalArgs args s) as [vs|err]; cbn [bind]; [|apply ref_error].
    eapply ref_bind; [apply Bodies|].
    intros r u v Memory; apply ref_ok,below_sets; split; [symmetry; exact Memory|exact (proj2 Rel)].
  - cbn [step]; rewrite (@args_below_correct args o s t Bound Rel).
    destruct (evalArgs args s) as [vs|err]; cbn [bind]; [|apply ref_error].
    unfold invoke; rewrite Source,Calls; apply ref_error.
Qed.
Print Assumptions ordinary_call_ref.
End AguaLInlineCallRef.
