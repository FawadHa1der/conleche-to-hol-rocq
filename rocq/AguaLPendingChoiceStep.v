(** Each successful installation step increments the queue length
    exactly when the source declaration calls for deferred checking.
    The original installation effect supplies the corresponding slot. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaCheckerSourceProgram
  AguaCheckerInstallDeclGuard AguaLInstallStepSuffix AguaLPendingDecode
  AguaLPendingSomeFrame AguaLPendingOriginStep AguaLPendingSourceOrder
  AguaLPendingPinFrame AguaLPendingChoice.
Import ListNotations X64Words AguaL AguaLPendingDecode AguaLPendingSomeFrame
  AguaLPendingOriginStep AguaLPendingSourceOrder AguaLPendingPinFrame
  AguaLPendingChoice.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingChoiceStep.

Local Opaque AguaCheckerSourceProgram exec invoke U W X64Words.eqb pendCount.

Lemma action base i d v fuel s values last :
  ContextAt base i d -> Frame base (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step" [W (Z.of_nat i);v] s = Ok (values,last) ->
  pendCount (heap last) =
    if eligible d then Datatypes.S (pendCount (heap s)) else pendCount (heap s).
Proof.
  intros Source First Run.
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Run)
    as (k & counts & counted & flushes & flushed & scratch & opened & results &
        acted & replies & done & _ & Count & Flush & Scratch & Go & _ & _ & Final & Branch).
  pose proof (preserve "tbl_cnt" _ _ _ _ _ base eq_refl eq_refl Count First) as F1.
  pose proof (preserve "flush_caches" _ _ _ _ _ base eq_refl eq_refl Flush F1) as F2.
  pose proof (preserve "scratch_enter" _ _ _ _ _ base eq_refl eq_refl Scratch F2) as F3.
  pose proof (AguaLPendingChoice.result base i d v k (setLocs opened [6%nat] scratch) results acted Source F3 Go) as Selected.
  assert (SameCount : pendCount (heap acted) = pendCount (heap s)).
  { exact (eq_trans (proj1 (unchanged_call "install_step_go" _ _ _ _ _ eq_refl Go))
      (eq_trans (proj1 (unchanged_call "scratch_enter" _ _ _ _ _ eq_refl Scratch))
      (eq_trans (proj1 (unchanged_call "flush_caches" _ _ _ _ _ eq_refl Flush))
        (proj1 (unchanged_call "tbl_cnt" _ _ _ _ _ eq_refl Count))))). }
  rewrite Final, <- SameCount.
  destruct Branch as [[Flag NoneCall]|[Flag SomeCall]]; rewrite Selected in Flag.
  - destruct (eligible d); [discriminate|].
    exact (proj1 (unchanged_call "is_none" _ _ _ _ _ eq_refl NoneCall)).
  - destruct (eligible d); [|discriminate].
    exact (proj1 (some_call _ _ _ _ _ _ _ _ _ SomeCall)).
Qed.

Theorem effect base i d v fuel s values last :
  ContextAt base i d -> Frame base (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [W (Z.of_nat i);v] s = Ok (values,last) ->
  Frame base (heap last) /\ Prefix (heap s) (heap last) /\
  if eligible d then
    pendCount (heap last) = Datatypes.S (pendCount (heap s)) /\
    exists g, Stored (heap last) (pendCount (heap s)) g (W (Z.of_nat i)) v
  else pendCount (heap last) = pendCount (heap s).
Proof.
  intros Source First Run.
  split; [exact (preserve "install_decl_step" _ _ _ _ _ base eq_refl eq_refl Run First)|].
  destruct (declaration _ _ _ _ _ _ Run) as [Keep Change]. split; [exact Keep|].
  destruct (checker_install_decl_guard _ _ _ _ _ _ Run)
    as (k & guardStart & checked & middle & actionStart & returned & done &
        _ & Start & Guard & _ & Middle & Install & _ & Final & _).
  assert (F : Frame base (heap actionStart)).
  { rewrite Middle. apply (preserve "and_pin_ok" _ _ _ _ _ base eq_refl eq_refl Guard).
    rewrite Start. exact First. }
  pose proof (action _ _ _ _ _ _ _ _ Source F Install) as Count.
  rewrite <- Final, Middle, (proj1 (unchanged_call "and_pin_ok" _ _ _ _ _ eq_refl Guard)),
    Start in Count.
  destruct (eligible d); [|exact Count]. split; [exact Count|].
  destruct Change as [Skip|[_ (g & Here & _)]].
  - rewrite Count in Skip. exact (False_rect _ (Nat.neq_succ_diag_l _ Skip)).
  - exists g. exact Here.
Qed.

End AguaLPendingChoiceStep.
Print Assumptions AguaLPendingChoiceStep.effect.
