(** The checked load itself gives room for the name slot. Modular
    cancellation keeps the six later stores away from that slot even
    without a bound on the initial allocation counter. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLBceLoads AguaLBceState AguaLFrontIdGet
  AguaLFrontInductiveInstallAbove AguaLInstallRowName AguaLDlpCopy
  AguaLErecCiCode AguaLErecCiEntry AguaLErecCiWrites
  AguaCheckerSourceProgram AguaCheckerErecCi AguaLPendingPinFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLFrontIdGet AguaLFrontInductiveInstallAbove AguaLInstallRowName AguaLDlpCopy
  AguaLErecCiCode AguaLErecCiWrites AguaLPendingPinFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAxiomRecord.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul set64 ld64.

Lemma different ptr n :
  U (W n) <> U (W 1) -> add ptr (W n) <> add ptr (W 1).
Proof.
  intros Diff Equal. rewrite (X64CompilerBin.add_comm ptr (W n)),
    (X64CompilerBin.add_comm ptr (W 1)) in Equal.
  apply install_add_right_injective in Equal. exact (Diff (f_equal U Equal)).
Qed.

Lemma readback m ptr idx kind slice amount name :
  ld64 (ciMemory m ptr idx kind slice amount) (tier0 136) (add ptr (W 1)) = Ok name ->
  name = installName m idx.
Proof.
  intro Load. pose proof (@AguaLBceLoads.ld64_bound _ _ _ _ Load) as Room.
  unfold ciMemory in Room. rewrite !AguaLBceState.size_set64 in Room.
  pose proof (front_id_ld64 _ _ _ _ Load) as Read. unfold ciMemory in Read.
  do 6 (rewrite read_word_set64_index in Read by (apply different; rewrite !U_W; discriminate)).
  rewrite read_word_set64, X64Words.eqb_refl in Read.
  assert (Inside : bound (add ptr (W 1))
      (words (set64 m (tier0 136) ptr kind) (tier0 136)) = true).
  { unfold bound. rewrite AguaLBceState.size_set64. apply Z.ltb_lt. exact Room. }
  rewrite Inside in Read. exact (eq_sym Read).
Qed.

Theorem loaded base fuel idx kind s values t name :
  Frame base (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_ci" [idx;kind] s = Ok (values,t) ->
  ld64 (heap t) (tier0 136) (add (hd (W 0) values) (W 1)) = Ok name ->
  name = installName base idx.
Proof.
  intros Before Run Load.
  destruct (AguaLErecCiEntry.execution AguaCheckerSourceProgram fuel "erec_ci"
    "erec_alloc" "dlp_copy" idx kind s values t checker_erec_ci_lookup Run)
    as (k & lo & amount & allocation & first & copied & second & record & third & signal & last &
        _ & _ & _ & Allocate & Copy & Record & Writes & Values & Final).
  pose proof (preserve "erec_alloc" _ _ _ _ _ base eq_refl eq_refl Allocate Before) as F1.
  pose proof (preserve "dlp_copy" _ _ _ _ _ base eq_refl eq_refl Copy F1) as F2.
  pose proof (preserve "erec_alloc" _ _ _ _ _ base eq_refl eq_refl Record F2) as F3.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Allocate) as A.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Copy) as C.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Record) as R.
  set (suffix := setLocs third [6%nat] record) in *.
  assert (Loc0 : locals suffix 0%nat = idx).
  { unfold suffix. cbn [setLocs setLoc locals Nat.eqb]. rewrite R.
    cbn [setLocs setLoc locals Nat.eqb]. rewrite C.
    cbn [setLocs setLoc locals Nat.eqb]. rewrite A. reflexivity. }
  destruct (AguaLErecCiWrites.execution AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    suffix idx (locals suffix 1%nat) (locals suffix 4%nat) (locals suffix 3%nat)
    (locals suffix 6%nat) signal last Loc0 eq_refl eq_refl eq_refl eq_refl Writes)
    as [Signal Memory].
  rewrite Values, Signal, Final in Load. cbn [hd retVal heap] in Load. rewrite Memory in Load.
  rewrite (readback _ _ _ _ _ _ _ Load).
  change (installName (heap third) idx = installName base idx).
  unfold installName, readWord. rewrite (proj1 F3). reflexivity.
Qed.

End AguaLPendingAxiomRecord.
Print Assumptions AguaLPendingAxiomRecord.readback AguaLPendingAxiomRecord.loaded.
