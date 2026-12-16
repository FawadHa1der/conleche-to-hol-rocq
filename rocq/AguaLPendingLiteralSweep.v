(** Preserve the original dividend width in register 1 alongside the
    registers already kept by the high-tier division loop. The two
    final trims use this width to bound the published quotient. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLPendingScratchPool
  AguaLPendingPoolLoop AguaLPendingPoolDivStep
  AguaCheckerSourceProgram AguaCheckerSourcePart033 AguaLPendingPoolDivLoops.
Import AguaLPendingPoolDivLoops.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLPendingScratchPool
  AguaLPendingPoolLoop AguaLPendingPoolDivStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralSweep.
Local Notation P := AguaCheckerSourceProgram.

Open Scope nat_scope.
Definition held := [4;5;6;1].
Definition DivGood c := forall k s sig t,
  step P (exec P k) c s = Ok (sig,t) ->
  locals s 14 = W 1 -> poolTier (locals s 6) = W 1 ->
  sig = Normal /\ Saved 14 held s t.

Local Opaque AguaCheckerSourceProgram exec invoke run W U poolTier.

Lemma simple c : compatible 14 held c = true -> DivGood c.
Proof. intros Clean k s sig t Run Tier _. exact (loop k 14 held c s sig t Run Clean Tier). Qed.

Lemma ptr s t : Saved 14 held s t -> poolTier (locals s 6) = W 1 -> poolTier (locals t 6) = W 1.
Proof.
  intros [Keep _] Tier. rewrite (Keep 6 (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  exact Tier.
Qed.

Lemma seq_good a b : DivGood a -> DivGood b -> DivGood (Seq a b).
Proof.
  intros Left Right k s sig t Run Tier Base. cbn [step] in Run.
  destruct (bind_ok Run) as [[st v] [Head Tail]].
  destruct (Left k s st v Head Tier Base) as [Done F]. subst st.
  destruct (Right k v sig t Tail (AguaLPendingPoolLoop.high _ _ _ _ F Tier) (ptr _ _ F Base)) as [Out G].
  exact (conj Out (join _ _ _ _ _ F G)).
Qed.

Lemma while_good test a : DivGood a -> DivGood (While test a).
Proof.
  intros Body k. induction k as [|k IH]; intros s sig t Run Tier Base;
    cbn [step] in Run;
    destruct (evalC test s) as [[|]|err]; cbn [bind] in Run; try discriminate.
  - destruct (bind_ok Run) as [[st v] [Head Tail]].
    destruct (Body 0 s st v Head Tier Base) as [Done F]. subst st.
    change (exec P 0 (While test a) v = Ok (sig,t)) in Tail.
    rewrite exec_zero in Tail. discriminate.
  - injection Run as Done End. subst sig t. exact (conj eq_refl (AguaLPendingPoolLoop.same _ _ _)).
  - destruct (bind_ok Run) as [[st v] [Head Tail]].
    destruct (Body (Datatypes.S k) s st v Head Tier Base) as [Done F]. subst st.
    change (exec P (Datatypes.S k) (While test a) v = Ok (sig,t)) in Tail.
    rewrite exec_unroll in Tail.
    destruct (IH v sig t Tail (AguaLPendingPoolLoop.high _ _ _ _ F Tier) (ptr _ _ F Base)) as [Out G].
    exact (conj Out (join _ _ _ _ _ F G)).
  - injection Run as Done End. subst sig t. exact (conj eq_refl (AguaLPendingPoolLoop.same _ _ _)).
Qed.

Lemma step_good bit :
  DivGood (Call [11] "div_step" [Var 6;Var 5;Var 2;Var 3;bit]).
Proof.
  intros k s sig t Run Tier Base.
  cbn [step evalArgs evalE bind] in Run.
  destruct (evalE bit s) as [v|err]; cbn [bind] in Run; [|discriminate].
  rewrite invoke_from_run in Run.
  destruct (run P k "div_step" [locals s 6;locals s 5;locals s 2;locals s 3;v] (heap s))
    as [[ws m]|err] eqn:Call; cbn [bind] in Run; [|discriminate].
  injection Run as Done End. subst sig t.
  pose proof (div_step _ _ _ _ _ _ _ _ _ Base Call) as FrameOK.
  split; [reflexivity|].
  refine (join 14 held s (State m (locals s)) _ _
    (slots 14 held (State m (locals s)) [11] ws eq_refl)).
  split; [intros; reflexivity|exact FrameOK].
Qed.

Lemma loops_good : DivGood loops.
Proof.
  unfold loops.
  apply seq_good; [apply simple; reflexivity|].
  unfold outer. cbn [body atSeq AguaCheckerSourceFn1065].
  apply while_good.
  do 5 (apply seq_good; [apply simple; reflexivity|]).
  apply seq_good; [|apply simple; reflexivity].
  apply while_good. apply seq_good; [apply simple; reflexivity|].
  apply seq_good; [apply step_good|apply simple; reflexivity].
Qed.

End AguaLPendingLiteralSweep.
