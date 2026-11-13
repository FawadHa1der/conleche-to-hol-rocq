(** Complete finite execution of the real limbs_eq loop returns its exact
    tagged-pool comparison; neither fuel exhaustion nor a bad load is success. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolEquality AguaLArenaStringReadCode
  AguaLArenaLimbsResolved AguaLArenaLimbsStep.
Import ListNotations X64Words AguaL AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsResolved AguaLArenaLimbsStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLimbsLoop.
Local Opaque U W.
Theorem limbs_loop p fuel s r final : LimbsResolved s -> exec p fuel limbsEqLoop s=Ok (r,final) ->
  heap final=heap s /\ ((r=Normal /\ limbsEqAt s=true) \/ (r=Returned [W 0] /\ limbsEqAt s=false)).
Proof.
  revert s r final; induction fuel as [|fuel IH]; intros s r final Res Run; [discriminate|].
  change (step p (exec p fuel) limbsEqLoop s=Ok (r,final)) in Run.
  unfold limbsEqLoop in Run; cbn [step evalC evalCmp evalE bind] in Run.
  destruct (U (locals s 3)<?U (locals s 2)) eqn:Guard; cbn [bind] in Run.
  - apply Z.ltb_lt in Guard.
    destruct (step p (exec p fuel) limbsEqBody s) as [[signal mid]|error] eqn:Body; cbn [bind] in Run; [|discriminate].
    destruct (limbs_body_model p (exec p fuel) s signal mid Res Guard Body) as [[Signal [State Different]]|[Signal [State Same]]].
    + subst signal mid; injection Run as Signal State; subst r final; split; [reflexivity|right; auto].
    + subst signal mid; change (exec p fuel limbsEqLoop (limbsAdvance s)=Ok (r,final)) in Run.
      destruct (IH (limbsAdvance s) r final (limbs_advance_resolved s Res) Run) as [Memory Result].
      split; [exact Memory|rewrite Same; exact Result].
  - apply Z.ltb_ge in Guard; injection Run as Signal State; subst r final; split; [reflexivity|left; split; [reflexivity|]].
    unfold limbsEqAt; apply pool_eq_end; exact Guard.
Qed.
Print Assumptions limbs_loop.
End AguaLArenaLimbsLoop.
