(** Both shifts use the current top and an unsigned guard.
    The left shift has two offsets. The first guard checks the
    operand length and reserves one extra cell before the second
    guard compares the shift in whole limbs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingTempListScratchLoops AguaLPendingTempListScratchBounds AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLPendingTempListScratchLoops AguaLPendingTempListScratchBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchShift.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma shift_bounds m a b :
  U (free m) < 1099511627776 -> U a < U (free m) ->
  U b <= U (sub (sub (free m) a) (W 1)) ->
  U a <= 4611686018427387904 /\ U b <= 4611686018427387904.
Proof.
  intros Limit First Second. pose proof (U_range (free m)). pose proof (U_range a).
  rewrite !sub_unsigned,one_unsigned in Second.
  rewrite (Z.mod_small (U (free m) - U a)) in Second by lia.
  rewrite Z.mod_small in Second by lia. lia.
Qed.
Lemma guards k c s :
  (Pair 12 6 1 s -> Scope k c s) -> Header 11 12 s ->
  Scope k (Seq
    (Ite (Compare Ule (space 11 12) (Var 1)) (Stop (Const (W 0))) Skip)
    (Seq (Ite (Compare Ult (Binary BSub (Binary BSub (space 11 12) (Var 1))
      (Const (W 1))) (Var 6)) (Stop (Const (W 0))) Skip) c)) s.
Proof.
  intros Next [Tag [Index Max]]. apply guard. intro One. apply guard. intro Two.
  unfold space in One,Two. cbn [evalC evalCmp evalE bind] in One,Two.
  rewrite Tag,Index in One,Two. injection One as First. injection Two as Second.
  apply Z.leb_gt in First. apply Z.ltb_ge in Second.
  destruct (shift_bounds (heap s) (locals s 1) (locals s 6) Max First Second) as [A B].
  exact (Next (conj Index (conj B A))).
Qed.
Local Ltac assign_step :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Local Ltac header :=
  split;[exact I|];intros u Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  assign_step;assign_step.
Local Ltac preserve :=
  apply (pass_header _ 11%nat 12%nat);[reflexivity|reflexivity|intros ?|assumption].
Lemma shl k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1114) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1114]. header.
  split;[|intros;apply quiet_scope;reflexivity]. split;[|exact I].
  apply guard. intros _.
  apply (pass_header _ 11%nat 12%nat);[reflexivity|reflexivity|intro a|].
  - intro A. preserve. intro B. preserve. intro C. apply guards;[intro PairC|exact C].
    apply (pass_pair _ 12%nat 6%nat 1%nat);[vm_compute;reflexivity|reflexivity|intros d PairD|exact PairC].
    apply (pass_pair _ 12%nat 6%nat 1%nat);[reflexivity|reflexivity|intros f PairF|exact PairD].
    apply (trailing _ 12%nat 6%nat 1%nat 8%nat);[reflexivity| | |exact PairF].
    + intros n v PairV. apply (pass_pair _ 12%nat 6%nat 8%nat);[reflexivity|reflexivity|intros w PairW|exact PairV].
      apply (pair_store _ 12%nat 6%nat 8%nat);[reflexivity|exact PairW].
    + intros tailState PairT. apply (pair_store _ 12%nat 6%nat 1%nat);[reflexivity|exact PairT].
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
Lemma shr k s : Capacity (heap s) -> Scope k (body AguaCheckerSourceFn1116) s.
Proof.
  intro Cap. cbn [body AguaCheckerSourceFn1116]. header.
  split;[|intros;apply quiet_scope;reflexivity]. split;[|apply quiet_scope;reflexivity].
  apply (pass_header _ 11%nat 12%nat);[reflexivity|reflexivity|intro a|].
  - intro A. preserve. intro B. preserve. intro C. split;[|exact I].
    preserve. intro D. preserve. intro E. apply (ordinary_guard _ 11%nat 12%nat 5%nat);[left;reflexivity|intro Room|exact E].
    apply (pass_range _ 12%nat 5%nat);[reflexivity|reflexivity|intros checkedState Check|exact Room].
    apply (single 12%nat 5%nat 8%nat);[reflexivity|reflexivity| |exact Check].
    intros n v Before. apply (skip_prefix 12%nat 5%nat 8%nat);[reflexivity|reflexivity|intros w ReadyAt|exact Before].
    apply (stored 12%nat 5%nat 8%nat);[reflexivity|exact ReadyAt].
  - split;[reflexivity|]. split;[reflexivity|exact (limit _ Cap)].
Qed.
End AguaLPendingTempListScratchShift.
