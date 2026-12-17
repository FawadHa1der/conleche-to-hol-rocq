(** The ROM writer uses the active cursor directly. The multiply/add
    helper keeps its two index registers over each iteration and only
    reaches its store below the count passed in from the decimal loop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaPool
  AguaLProtectedControlCell AguaLFrontNatLiteralArithmeticCode
  AguaLPendingSliceSingle AguaLPendingSliceCopies AguaLPendingSliceDirect
  AguaLPendingSliceCount AguaLPendingTempListAfterFrontierOffsets
  AguaCheckerSourcePart045 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaPool
  AguaLProtectedControlCell AguaLFrontNatLiteralArithmeticCode
  AguaLPendingSliceCopies AguaLPendingSliceCount AguaLPendingTempListAfterFrontierOffsets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierMad.
Local Notation P := AguaCheckerSourceProgram.
Lemma mad_code : lookup P "nat_mad" = Some exactNatMad.
Proof. reflexivity. Qed.
Lemma rom_code : lookup P "rom_lit" = Some AguaCheckerSourceFn1454.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma rom k s : Scope k (body AguaCheckerSourceFn1454) s.
Proof.
  cbn [body AguaCheckerSourceFn1454].
  split;[exact I|]. intros a Read. rewrite (AguaLPendingSliceDirect.loaded _ 1 _ _ Read).
  split;[exact I|]. intros b Tier. cbn [step evalE bind] in Tier. injection Tier as B. subst b.
  split;[exact I|]. intros c Index. cbn [step evalE bind] in Index. injection Index as C. subst c.
  split;[apply quiet;reflexivity|]. intros d Guard.
  rewrite (AguaLPendingSliceSingle.stopped _ _ _ _ _ Guard).
  split;[apply quiet;reflexivity|]. intros e Early.
  rewrite (AguaLPendingSliceSingle.stopped_branch _ _ _ _ _ _ _ _ Early).
  split;[|intros;apply quiet;reflexivity].
  intros u x Tag At _. change (Ok (poolTier (poolTop (heap s))) = Ok u) in Tag.
  change (Ok (poolIndex (poolTop (heap s))) = Ok x) in At.
  injection Tag as A. injection At as E. subst u x. split;[reflexivity|apply Z.le_refl].
Qed.
Definition Running s :=
  locals s 7 = poolTier (poolTop (heap s)) /\ locals s 8 = poolIndex (poolTop (heap s)) /\
  U (locals s 8) + U (locals s 1) < 1099511627776.
Definition Bounded s := Running s /\ U (locals s 4) < U (locals s 1).
Definition saved c := controlSafeb (W 0) (fun _ => false) c &&
  unwritten 7 c && unwritten 8 c && unwritten 1 c.
Lemma keep c : saved c = true -> Keeps Running c.
Proof.
  unfold saved. intros Good k s t Start Run.
  apply andb_true_iff in Good as [AB Count]. apply andb_true_iff in AB as [A Index].
  apply andb_true_iff in A as [Safe Tag].
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  assert (Top : poolTop (heap t) = poolTop (heap s)).
  { exact (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s Normal t Safe
        (eq_trans (exec_unroll P k c s) Run)). }
  unfold Running. rewrite Top,(post_locals Post _ (outside _ _ Tag)),
    (post_locals Post _ (outside _ _ Index)),(post_locals Post _ (outside _ _ Count)).
  exact Start.
Qed.
Lemma before k c tail s : silent c = true -> saved c = true -> unwritten 4 c = true ->
  (forall t, Bounded t -> Scope k tail t) ->
  Bounded s -> Scope k (Seq c tail) s.
Proof.
  intros Clean Same Counter Next [Start Test]. split;[apply quiet;exact Clean|].
  intros t Run. apply Next. split;[exact (keep c Same _ _ _ Start Run)|].
  pose proof (@fsound_stepExec P (Nat.pred k) c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  unfold saved in Same. apply andb_true_iff in Same as [_ Count].
  rewrite (post_locals Post _ (outside _ _ Counter)),(post_locals Post _ (outside _ _ Count)).
  exact Test.
Qed.
Lemma one k s : Bounded s -> Scope k natMadIteration s.
Proof.
  intro Initial. unfold natMadIteration.
  apply before;[reflexivity|reflexivity|reflexivity| |exact Initial]. intros a A.
  apply before;[reflexivity|reflexivity|reflexivity| |exact A]. intros b B.
  apply before;[reflexivity|reflexivity|reflexivity| |exact B]. intros c C.
  split;[|intros;exact I]. destruct C as [(Tag & Index & Room) Guard].
  intros u x Tier At _. change (Ok (locals c 7) = Ok u) in Tier.
  change (Ok (add (locals c 8) (locals c 4)) = Ok x) in At.
  injection Tier as T. injection At as E. subst u x.
  split;[exact Tag|]. rewrite <- Index. apply offset. lia.
Qed.
Theorem mad k s : Base s -> Scope k (body exactNatMad) s.
Proof.
  intros [Top Space]. cbn [body exactNatMad].
  split;[exact I|]. intros a SetTag. cbn [step evalE bind] in SetTag. injection SetTag as A. subst a.
  split;[exact I|]. intros b SetIdx. cbn [step evalE bind] in SetIdx. injection SetIdx as B. subst b.
  split;[|intros;exact I]. exists Running. split.
  - change (poolTier (locals s 0) = poolTier (poolTop (heap s)) /\
      poolIndex (locals s 0) = poolIndex (poolTop (heap s)) /\
      U (poolIndex (locals s 0)) + U (locals s 1) < 1099511627776).
    rewrite <- Top. split;[reflexivity|]. split;[reflexivity|exact Space].
  - split;[apply keep;reflexivity|]. intros n u Start Test.
    change (Ok (U (locals u 4) <? U (locals u 1)) = Ok true) in Test.
    injection Test as Check. exact (one _ _ (conj Start (proj1 (Z.ltb_lt _ _) Check))).
Qed.
End AguaLPendingTempListAfterFrontierMad.
Print Assumptions AguaLPendingTempListAfterFrontierMad.rom
  AguaLPendingTempListAfterFrontierMad.mad.
