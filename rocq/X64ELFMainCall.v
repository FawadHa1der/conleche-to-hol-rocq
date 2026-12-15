(** The relative CALL made by main in the default sequential branch.
    Both the five instruction bytes and the read-only pin data are
    part of the mapped ELF, before the checker text. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64NumericExecution X64NumericDecode
  X64DecodeRM X64DecodeChecker X64CheckerELFBytes X64ELFSegments X64ELFRelocations
  X64ELFMapping AguaLGenLea.
Import ListNotations X64Words X64 X64Memory X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64NumericExecution X64NumericDecode
  X64DecodeRM X64DecodeChecker X64CheckerELFBytes X64ELFSegments X64ELFRelocations
  X64ELFMapping AguaLGenLea.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ELFMainCall.

Definition mainDisp := [B 141;B 175;B 2;B 0].
Definition mainCall := B 232 :: mainDisp.
Definition callPC bias := W (1499044 + bias).
Definition returnPC bias := W (1499049 + bias).
Definition startPC bias := W (1675062 + bias).

Lemma disp_read tail : signedLE 4 (mainDisp ++ tail) = Some 176013.
Proof.
  apply (proj2 (signedLE_prefix 4 mainDisp tail 176013 ltac:(vm_compute; reflexivity))).
Qed.

Lemma return_offset bias : offset (callPC bias) 5 = returnPC bias.
Proof.
  unfold offset, callPC, returnPC. rewrite U_W, W_add_mod. apply (f_equal W).
  change (1499044 + bias + 5 = 1499049 + bias). lia.
Qed.

Lemma call_target bias tail : numericTarget (callPC bias) (mainCall ++ tail) = startPC bias.
Proof.
  change (displacementTarget (callPC bias) 5 4 (mainDisp ++ tail) = startPC bias).
  unfold displacementTarget. rewrite disp_read, return_offset.
  unfold returnPC, startPC. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Lemma call_decode bias tail :
  numericDecode (callPC bias) (mainCall ++ tail) = Some (Call EmptyString,5%nat).
Proof.
  change (relative (fun _ => numericTarget (callPC bias) (mainCall ++ tail))
    EmptyString (callPC bias) Call 5 4 (mainDisp ++ tail) = Some (Call EmptyString,5%nat)).
  unfold relative. rewrite disp_read, call_target, return_offset.
  assert (Target : add (returnPC bias) (W 176013) = startPC bias).
  { unfold returnPC, startPC. rewrite W_add_W. apply (f_equal W). lia. }
  rewrite Target, X64Words.eqb_refl. reflexivity.
Qed.

(** Fetch the live bytes. The CALL uses no undefined flag bits. *)
Lemma call_step bias d bits :
  BytesAt (dmem d) (callPC bias) mainCall ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  choose (numericExecute (State d (callPC bias))) bits =
    Some (State (callState d (returnPC bias)) (startPC bias),bits).
Proof.
  intros Code [old Stack].
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [mainCall mainDisp List.length]; lia))
    as [tail Window].
  unfold numericExecute. cbn [machine pc]. rewrite Window, call_decode, call_target, return_offset.
  change (choose (writeMem 8 (setReg d RSP (callSP d)) (callSP d) (returnPC bias)
    (fun d' => Done (State d' (startPC bias)))) bits =
    Some (State (callState d (returnPC bias)) (startPC bias),bits)).
  unfold writeMem. cbn [setReg dmem]. rewrite Stack. reflexivity.
Qed.

Lemma read_only_mapping f va old :
  0 <= va < 1493968 ->
  mapByte (loads header) f va old = Some (octet f va).
Proof.
  intro Inside. rewrite checker_loads.
  cbn [mapByte X64ELFSegments.address fileOffset memSize fileSize].
  rewrite (inside_yes va 0 1493968 ltac:(lia)),
    (proj2 (Z.ltb_lt (va - 0) 1493968) ltac:(lia)).
  replace (0 + (va - 0)) with va by lia. reflexivity.
Qed.

Lemma executable_mapping f va old :
  1498064 <= va < 2633648 ->
  mapByte (loads header) f va old = Some (octet f (va - 4096)).
Proof.
  intro Inside. rewrite checker_loads.
  cbn [mapByte X64ELFSegments.address fileOffset memSize fileSize].
  rewrite (inside_no va 0 1493968 ltac:(lia)),
    (inside_yes va 1498064 1135584 ltac:(lia)),
    (proj2 (Z.ltb_lt (va - 1498064) 1135584) ltac:(lia)).
  replace (1493968 + (va - 1498064)) with (va - 4096) by lia. reflexivity.
Qed.

Local Opaque header dynamic relas loads relocations.
Lemma embedded_pins f text pins bias value old :
  CheckerFile f text -> FileAt f 12400 pins -> Z.of_nat (List.length pins) = 1441908 ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  BytesAt (install f bias value old) (W (12400 + bias)) pins.
Proof.
  intros FileOK [_ [_ Read]] Size Low High i x At.
  assert (Bound : (i < List.length pins)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  rewrite (installed _ _ _ _ _ _ FileOK).
  unfold offset. rewrite (U_W (12400 + bias)), W_add_mod.
  rewrite (U_W (12400 + bias + Z.of_nat i)), Z.mod_small by lia.
  rewrite relocate_outside.
  - rewrite read_only_mapping by lia.
    replace (12400 + bias + Z.of_nat i - bias) with (12400 + Z.of_nat i) by lia.
    exact (f_equal (@Some byte) (Read _ _ At)).
  - intros slot Member. pose proof (checker_relocations slot Member). lia.
Qed.

Lemma embedded_call f text bias value old :
  CheckerFile f text -> FileAt f 1494948 mainCall ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  BytesAt (install f bias value old) (callPC bias) mainCall.
Proof.
  intros FileOK [_ [_ Read]] Low High i x At.
  assert (Bound : (i < List.length mainCall)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  change (i < 5)%nat in Bound.
  rewrite (installed _ _ _ _ _ _ FileOK).
  unfold offset, callPC. rewrite (U_W (1499044 + bias)), W_add_mod.
  rewrite (U_W (1499044 + bias + Z.of_nat i)), Z.mod_small by lia.
  rewrite relocate_outside.
  - rewrite executable_mapping by lia.
    replace (1499044 + bias + Z.of_nat i - bias - 4096) with (1494948 + Z.of_nat i) by lia.
    exact (f_equal (@Some byte) (Read _ _ At)).
  - intros slot Member. pose proof (checker_relocations slot Member). lia.
Qed.

End X64ELFMainCall.
Print Assumptions X64ELFMainCall.call_step.
Print Assumptions X64ELFMainCall.embedded_pins.
Print Assumptions X64ELFMainCall.embedded_call.
