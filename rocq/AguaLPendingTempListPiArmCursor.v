(** The actual promotion prefix preserves the high cursor CTL[0]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBce AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLFrontPoolRoom
  AguaLPendingPinAllocate AguaLPendingSliceDirect AguaLPendingSliceCopies
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSlicePoolTier
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSlicePromote AguaLPendingTempListAfterPiHigh AguaLPendingTempListPiLocate
  AguaLPendingSliceSingle AguaLPendingTempListPiPromote
  AguaCheckerSourceProgram AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLFrontPoolRoom
  AguaLPendingSliceCopies AguaLPendingSliceBounds AguaLPendingSliceGuards.
Import AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSlicePromote AguaLPendingSliceSingle.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiArmCursor.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Fixpoint Scope (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At "pls_arm" (Datatypes.S k) a s -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => clean a = true
  | St64 _ _ e => forall b d x, e = Binary BAdd b d ->
      evalE b s = Ok x -> x = poolTop (heap s)
  | _ => True
  end.
Lemma silent k c s : clean c = true -> Scope k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good;cbn [AguaLPendingSliceSingle.clean] in Good;cbn [Scope];
    try exact I;try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa s A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
Qed.
Lemma arm k s : Scope k (body AguaCheckerSourceFn1303) s.
Proof.
  cbn [body AguaCheckerSourceFn1303].
  do 7 (split;[apply silent;reflexivity|];intros ? _ _).
  split;[exact I|]. intros mid Run Site.
  split;[|intros;apply silent;reflexivity].
  intros b d x Cmd Base. injection Cmd as L R. subst b d.
  cbn [evalE] in Base. injection Base as X. subst x.
  pose proof (@fsound_stepExec P k promote _ AguaLBce.empty Normal mid Run
    (holds_empty _)) as Post.
  pose proof (AguaLPendingTempListAfterPiHigh.before input pins _ _ _ _ Site) as High.
  rewrite (post_locals Post 4%nat (AguaLPendingSliceCopies.outside 4%nat promote eq_refl)).
  rewrite (AguaLPendingTempListPiPromote.promote _ _ _ _ _ Run High).
  exact (proj1 (AguaLPendingTempListPiLocate.origin input pins _ _ Site)).
Qed.
Lemma reached owner n c s : At owner n c s ->
  owner = "pls_arm" -> match n with O => True | Datatypes.S k => Scope k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (IH Which)).
  - subst owner. exact (proj2 (IH eq_refl) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (silent _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - subst f. rewrite AguaLPendingSlicePromote.code in Lookup.
    injection Lookup as Eq. subst fd. destruct k;[exact I|exact (arm _ _)].
Qed.
End Actual.
End AguaLPendingTempListPiArmCursor.
Print Assumptions AguaLPendingTempListPiArmCursor.reached.
