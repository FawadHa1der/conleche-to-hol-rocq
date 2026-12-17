(** Invert the wrapper up to its intern_ls call. The high tier
    forces the actual pool_copy0 branch. The only intervening memory
    update clears CTL[1]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingSliceCopies AguaLPendingSlicePromote AguaLPendingSliceArmSite
  AguaLPendingSliceBounds AguaLPendingSliceBypass
  AguaLPendingTempListAfterPiTier AguaLPendingTempListAfterPiHigh
  AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaLPendingTempListAfterPiArm.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceCopies AguaLPendingSliceBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiPaths.
Local Notation P := AguaCheckerSourceProgram.
Module A := AguaLPendingTempListAfterPiArm.
Module B := AguaLPendingSliceBypass.
Lemma different : X64Words.eqb (W 1) (W 0) = false.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke run set64 bound add ld64
  X64Words.eqb poolTier.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Produced k start vs out base initial replies after m o n :=
  A.Origin input pins (Datatypes.S k) start vs out n base /\
  At "pi_ls" (Datatypes.S k) (B.prepare 0) initial /\
  heap initial = set64 out (tier0 1) (W 0) (add base n) /\
  invoke P (exec P k) "pool_copy0" [base;n] initial = Ok (replies,after) /\
  o = hd (W 0) replies /\ m = set64 (heap after) (tier0 1) (W 1) (W 0).
Definition Source k m o n :=
  exists start vs out base initial replies after,
    Produced k start vs out base initial replies after m o n.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_ls")
  | _ => true
  end.
Fixpoint Scope (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At "pi_ls" (Datatypes.S k) a s -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => quiet a = true
  | Call _ f es => f = "intern_ls" -> forall o n,
      evalArgs es s = Ok [o;n] -> Source k (heap s) o n
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma wrapper k s :
  A.Published input pins (Datatypes.S k) s ->
  Scope k (body (B.two "intern_ls")) s.
Proof.
  intros (start & vs & out & Parent & Published).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Parent))))) as Tier.
  cbn [body B.two B.bracket].
  split;[apply plain;reflexivity|]. intros a Prep Path.
  cbn [B.prepare step evalC evalCmp evalE evalArgs bind] in Prep.
  change (evalBin BShr (locals s 0) (W 40)) with (poolTier (locals s 0)) in Prep.
  rewrite Tier,different in Prep. cbn [negb bind step evalE evalArgs] in Prep.
  destruct (invoke P (exec P k) "pool_copy0" [locals s 0;locals s 1] s)
    as [[replies after]|err] eqn:Copy; cbn [bind] in Prep;[|discriminate].
  injection Prep as A0. subst a.
  split;[apply plain;reflexivity|]. intros b Save _.
  cbn [step evalE bind setLocs setLoc heap] in Save.
  destruct (ld64 (heap after) (tier0 1) (W 1));cbn [bind] in Save;[|discriminate].
  injection Save as B0. subst b.
  split;[apply plain;reflexivity|]. intros c Clear _.
  cbn [step evalE bind setLocs setLoc heap] in Clear.
  destruct (bound (W 1) (words (heap after) (tier0 1))); [|discriminate Clear].
  injection Clear as C0. subst c.
  split;[|intros;apply plain;reflexivity].
  intros _ o n Args. cbn [evalArgs evalE bind setHeap setLocs setLoc locals Nat.eqb] in Args.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Copy) in Args.
  injection Args as Off Len. subst o n.
  exists start,vs,out,(locals s 0),s,replies,after.
  exact (conj Parent (conj Path (conj Published (conj Copy (conj eq_refl eq_refl))))).
Qed.
Lemma reached owner n c s : At owner n c s ->
  owner = "pi_ls" -> match n with O => True | Datatypes.S k => Scope k c s end.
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
  - exact (plain _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - subst f. rewrite B.piU in Lookup.
    injection Lookup as Eq. subst fd. destruct k;[exact I|].
    exact (wrapper _ _ (A.published _ _ _ _ _ _ _ _ Path Args)).
Qed.
Theorem source k outputs args s o n :
  At "pi_ls" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> Source k (heap s) o n.
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl eq_refl o n). Qed.
End Loaded.
End AguaLPendingTempListAfterPiPaths.
Print Assumptions AguaLPendingTempListAfterPiPaths.source.
