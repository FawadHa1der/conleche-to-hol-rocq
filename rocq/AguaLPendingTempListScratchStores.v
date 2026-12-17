(** For every nonconstant high pool writer, the stored word
    is narrow or its physical address is at or beyond CTL[0].
    Neither case needs the contents of the existing row. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempHandles AguaLPendingSliceBypass AguaCheckerSourcePart041
  AguaLPendingTempListAfterWrites AguaLPendingTempListAfterListStores AguaLPendingTempListAfterRomPaths
  AguaLPendingTempListAfterSpn AguaLPendingTempListAfterFrontierReach AguaLPendingTempListPiPosition
  AguaLPendingTempListPiScratch AguaLPendingTempListPiResult AguaLPendingTempListScratchArithmetic
  AguaLPendingTempListScratchDigits AguaLPendingTempListScratchOne AguaLPendingTempListScratchIwReady.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempHandles AguaLPendingTempListPiScratch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchStores.
Local Notation P := AguaCheckerSourceProgram.
Local Notation arithmetic := AguaLPendingTempListScratchArithmetic.arithmetic.
Local Notation parser := AguaLPendingTempListAfterFrontierReach.covered.
Local Notation small_list := AguaLPendingTempListAfterListStores.parser.
Local Notation writers := AguaLPendingTempListAfterWrites.writers.
Local Notation constant := AguaLPendingTempListAfterWrites.constant.
Fixpoint copies c := match c with
  | Seq a b | Ite _ a b => copies a && copies b
  | While _ a => copies a
  | St64T _ (Const v) _ _ => X64Words.eqb v (W 0)
  | St64T _ _ _ _ => false
  | _ => true
  end.
Lemma shape fuel initial owner k c s :
  site fuel initial owner k c s -> owner = "pool_copy0" -> copies c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - specialize (IH Pick). cbn [copies] in IH. apply andb_true_iff in IH. exact (proj1 IH).
  - specialize (IH Pick). cbn [copies] in IH. apply andb_true_iff in IH. exact (proj2 IH).
  - specialize (IH Pick). cbn [copies] in IH. apply andb_true_iff in IH.
    destruct b;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH Pick).
  - exact (IH Pick).
  - subst name. rewrite AguaLPendingSliceBypass.copyCode in Lookup.
    injection Lookup as Eq. subst fd. reflexivity.
Qed.
Lemma copy_low fuel initial k tier j e s u :
  site fuel initial "pool_copy0" k (St64T 0 tier j e) s ->
  evalE tier s = Ok u -> tierA 0 u = tier0 0.
Proof.
  intros Path Eval. pose proof (shape _ _ _ _ _ _ Path eq_refl) as Good.
  destruct tier as [v|y|op l d|z a|z a|z|z|cmp l d|data a|g|z r a|z r|src a|z r a|z r a high];
    try discriminate Good.
  change (X64Words.eqb v (W 0) = true) in Good. apply X64Words.eqb_spec in Good.
  cbn [evalE] in Eval. injection Eval as Eq. subst u v. reflexivity.
Qed.
Lemma cases owner : writers owner = true ->
  arithmetic owner = true \/ parser owner = true \/ small_list owner \/
  owner = "iw_pool" \/ owner = "name_rec_i" \/ owner = "pool_copy0" \/
  owner = "promote_l_pool" \/ owner = "spn_pool" \/ owner = "stk_pool" \/ owner = "str_ls1".
Proof.
  unfold AguaLPendingTempListAfterWrites.writers. intro Pick.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;
    unfold AguaLPendingTempListAfterListStores.parser;
    first [left;reflexivity|right;left;reflexivity|right;right;
      first [left;left;reflexivity|left;right;reflexivity|
        right;repeat first [reflexivity|left;reflexivity|right]]].
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64 abiFuelM.
Lemma before m i o n x : poolTier (poolTop m) = W 1 ->
  Geometry m i o n -> Covers o n x -> U x < U (poolIndex (poolTop m)).
Proof.
  intros Hot [_ End] [_ Cover]. apply (f_equal U) in Hot.
  rewrite pool_tier_unsigned,one_unsigned in Hot. rewrite pool_index_unsigned.
  pose proof (Z.div_mod (U (poolTop m)) 1099511627776 ltac:(lia)). lia.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma narrow owner k tier j e s u x v :
  writers owner = true -> constant e = false ->
  At owner (Datatypes.S k) (St64T 0 tier j e) s ->
  evalE tier s = Ok u -> tierA 0 u = Tiered 0 true ->
  evalE j s = Ok x -> evalE e s = Ok v ->
  U x < U (poolIndex (poolTop (heap s))) -> Low v.
Proof.
  intros Pick Nonconstant Path Tag High Index Value Less.
  destruct (cases owner Pick) as [Math|[Parse|[ListCase|[Iw|[Name|[Copy|[Promote|[Spn|[Stk|One]]]]]]]]].
  - pose proof (AguaLPendingTempListScratchArithmetic.position input pins _ _ _ _ _ _ _ _
      Path Math Nonconstant Index). lia.
  - pose proof (proj2 (AguaLPendingTempListAfterFrontierReach.position input pins _ _ _ _ _ _ _ _
      Path Parse Tag Index)). lia.
  - exact (AguaLPendingTempListAfterListStores.store input pins abiFuelM _ _ _ _ _ _ _ _
      ListCase Path Value).
  - subst owner. exact (AguaLPendingTempListScratchIwReady.narrow input pins _ _ _ _ _ _ _ Path Value).
  - subst owner. exact (AguaLPendingTempListScratchDigits.narrow _ _ _ _ _ _ _ _ _ Path Nonconstant Value).
  - subst owner. rewrite (copy_low _ _ _ _ _ _ _ _ Path Tag) in High. discriminate.
  - subst owner. pose proof (AguaLPendingTempListPiPosition.position input pins _ _ _ _ _ _ _
      Path Index). lia.
  - subst owner. exact (AguaLPendingTempListAfterSpn.narrow _ _ _ _ _ _ _ _ _ Path Value).
  - subst owner. exact (AguaLPendingTempListAfterRomPaths.store input pins abiFuelM _ _ _ _ _ _ _
      Path Value).
  - subst owner. exact (AguaLPendingTempListScratchOne.store input pins _ _ _ _ _ _ _ Path Value).
Qed.
Theorem stores : Stores input pins.
Proof.
  intros owner k tier j e s u x v i o n Pick Nonconstant Path Tag High Index Value
    _ Top _ Geom _ Hit _.
  exact (narrow _ _ _ _ _ _ _ _ _ Pick Nonconstant Path Tag High Index Value
    (before _ _ _ _ _ Top Geom Hit)).
Qed.
End Actual.
End AguaLPendingTempListScratchStores.
