(** One actual shared-limb comparison either returns false immediately or
    advances the finite cursor, retaining the defined pool equality model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolEquality
  AguaLArenaStringReadCode AguaLArenaLimbsResolved.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsResolved.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLimbsStep.
Local Opaque U W.
Theorem limbs_body_model p k s r final : LimbsResolved s -> U (locals s 3)<U (locals s 2) ->
  step p k limbsEqBody s=Ok (r,final) ->
  (r=Returned [W 0] /\ final=s /\ limbsEqAt s=false) \/
  (r=Normal /\ final=limbsAdvance s /\ limbsEqAt s=limbsEqAt final).
Proof.
  intros Res Less; unfold limbsEqBody; cbn [step].
  destruct (evalC limbsCompare s) as [different|error] eqn:Read; cbn [bind]; [|discriminate].
  pose proof (limbs_compare_read s different Res Less Read) as Compare; symmetry in Compare.
  destruct different; cbn [step evalArgs evalE bind].
  - intro Run; injection Run as Signal Output; subst r final; left; split; [reflexivity|split; [reflexivity|]].
    unfold limbsEqAt; apply pool_eq_different; [exact Less|].
    apply eqb_false; now apply Bool.negb_true_iff in Compare.
  - intro Run; injection Run as Signal Output; subst r final; right; split; [reflexivity|split; [reflexivity|]].
    apply limbs_eq_advance; [exact Less|].
    apply eqb_spec; now apply Bool.negb_false_iff in Compare.
Qed.
Print Assumptions limbs_body_model.
End AguaLArenaLimbsStep.
