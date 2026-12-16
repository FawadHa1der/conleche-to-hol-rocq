(** The standard-axiom shortcut cannot push sorryAx. Its two entry tests
    compare the record name against the actual propext and choice pins. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLFrontIdGet AguaLProtectedArray AguaLPendingDeclSafe
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingChoice AguaLPendingPinFrame
  AguaLPendingAxiomName AguaCheckerSourceProgram AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLFrontIdGet AguaLProtectedArray AguaLArenaPromotionList AguaLPendingChoice
  AguaLPendingPinFrame AguaLPendingAxiomName.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAxiomStandard.

Lemma code : lookup AguaCheckerSourceProgram "std_axiom_ok" = Some AguaCheckerSourceFn1537.
Proof. reflexivity. Qed.

Lemma check_safe : AguaLPendingDeclSafe.stable "check_constant_val" = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run U W add X64Words.eqb ld64 key cell.

Lemma checked_words k args m values t :
  run AguaCheckerSourceProgram k "check_constant_val" args m = Ok (values,t) ->
  words t (tier0 136) = words m (tier0 136).
Proof.
  intro Run.
  exact (call_array_preserved 136 AguaLPendingDeclSafe.stable AguaCheckerSourceProgram k
    "check_constant_val" args _ values _
    (array_program_closed _ _ _ (proj1 AguaLPendingDeclSafe.pool_safe)) check_safe
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) (tier0 136) eq_refl).
Qed.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl] in H.

Theorem sorry_fails base i cv v ptr m fuel values t :
  ContextAt base i (DeclAxiom cv) -> Frame base m ->
  readWord m (tier0 136) ptr = key base i ->
  Name_eqb (cv_name cv) sorryAxName = true ->
  run AguaCheckerSourceProgram fuel "std_axiom_ok" [v;ptr] m = Ok (values,t) ->
  values = [W 0].
Proof.
  intros Source Kept Name Sorry Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Call))
    as (signal & last & H & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H. cbn [AguaCheckerSourceFn1537 body] in H. reduce_body H.
  rewrite invoke_from_run in H. cbn [heap] in H.
  destruct (run AguaCheckerSourceProgram k "pin_at" [W 32] m)
    as [[left m1]|err] eqn:P; reduce_body H; [|discriminate].
  destruct (pin_read base k m 32%nat _ _ Kept P) as [Pval Pmem]. subst left m1.
  destruct (ld64 m (tier0 136) ptr) as [name|err] eqn:Load; reduce_body H; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Load) as Read. rewrite Name in Read. subst name.
  reduce_body H. rewrite (AguaLPendingAxiomName.different _ _ _ 32%nat Source Sorry ltac:(cbn; auto)) in H. reduce_body H.
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "pin_at" [W 33] m)
    as [[right m2]|err] eqn:Q; reduce_body H; [|discriminate].
  destruct (pin_read base k m 33%nat _ _ Kept Q) as [Qval Qmem]. subst right m2.
  reduce_body H. rewrite (AguaLPendingAxiomName.different _ _ _ 33%nat Source Sorry ltac:(cbn; auto)) in H.
  reduce_body H. injection H as Emit Done. subst signal. exact Result.
Qed.

End AguaLPendingAxiomStandard.
Print Assumptions AguaLPendingAxiomStandard.checked_words AguaLPendingAxiomStandard.sorry_fails.
