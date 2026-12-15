(** Recover the indexed constant header and value from the actual erec_ci
    invocation. Every handle comes from the low 32 bits stored by the
    staged program, including the parameter vector it copied from DLP. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle
  AguaLArenaHandleBitOps AguaLArenaMemory AguaLBcePostContract AguaLBcePost
  AguaLFrontParamPutValues AguaLErecAlloc AguaLErecAllocMeaning AguaLDlpCopy
  AguaLErecCiCode AguaLErecCiWrites AguaLErecCiPool AguaLErecCiReadback
  AguaLErecParameterWords AguaLErecStoredFields AguaLEnvRec AguaLEnvRecReadback.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle
  AguaLArenaHandleBitOps AguaLArenaMemory AguaLBcePostContract AguaLBcePost
  AguaLFrontParamPutValues AguaLErecAlloc AguaLErecAllocMeaning AguaLDlpCopy
  AguaLErecCiCode AguaLErecCiWrites AguaLErecStoredFields AguaLEnvRec AguaLEnvRecReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvRecCi.

Definition levelArgs m index := paramWords m (declWord m index 3) (declWord m index 4).
Definition headerAt m index := CV
  (decode (mask32 (declWord m index 2)))
  (map (@decode NameKind) (map mask32 (levelArgs m index)))
  (decode (mask32 (declWord m index 5))).
Definition valueAt m index := @decode ExprKind (mask32 (declWord m index 6)).

Local Opaque U W add mul readWord decode.
Lemma mask_fit w : U (mask32 w) < hmodulus.
Proof.
  change (U (evalBin BAnd w (W (Z.ones 32))) < hmodulus).
  rewrite word_and_ones by (unfold wordModulus; cbn; lia).
  rewrite U_W. change (2^32) with hmodulus.
  pose proof (Z.mod_pos_bound (U w) hmodulus ltac:(unfold hmodulus; lia)).
  rewrite Z.mod_small by (unfold wordModulus, hmodulus in *; lia). lia.
Qed.

Lemma decode_list a off indices ws :
  Forall (fun w => U w < hmodulus) ws ->
  map (fun j => nth_error a (off + j)) indices = map (@Some word) ws ->
  readHandles NameKind a off indices = Some (map (@decode NameKind) ws).
Proof.
  revert ws. induction indices as [|j rest IH]; intros [|w ws] Small Reads;
    cbn [map] in Reads; try discriminate; [reflexivity|].
  injection Reads as Head Tail. apply Forall_cons_iff in Small as [Fit Fits].
  cbn [readHandles map]. unfold handleAt at 1.
  rewrite Head, (proj2 (Z.ltb_lt _ _) Fit), (IH _ Fits Tail). reflexivity.
Qed.

Lemma parameter_slice m base amount ws :
  U base + U amount <= U (readWord m (tier0 1) (W 129)) ->
  U base + U amount <= Z.of_nat (List.length (words m (tier0 136))) ->
  recordWords m base (Z.to_nat (U amount)) = map mask32 ws ->
  hslice NameKind (active m) (Z.to_nat (U base)) (Z.to_nat (U amount)) =
    Some (map (@decode NameKind) (map mask32 ws)).
Proof.
  intros Live Room Params. unfold hslice. apply decode_list.
  - apply Forall_forall. intros w InList. apply in_map_iff in InList as [v [<- _]]. apply mask_fit.
  - rewrite <- Params. unfold recordWords. rewrite map_map. apply map_ext_in.
    intros j Member. apply in_seq in Member.
    pose proof (U_range amount). pose proof (U_range base).
    pose proof (U_range (readWord m (tier0 1) (W 129))).
    assert (Addr : U (add base (W (Z.of_nat j))) = U base + Z.of_nat j).
    { apply (AguaLErecStoredFields.address base (U amount)); lia. }
    replace (Z.to_nat (U base) + j)%nat with (Z.to_nat (U (add base (W (Z.of_nat j))))) by lia.
    apply present; lia.
Qed.

Lemma masked_fields source m index code pointer base amount :
  U pointer + 8 <= U (readWord m (tier0 1) (W 129)) ->
  U pointer + 8 <= Z.of_nat (List.length (words m (tier0 136))) ->
  recordWords m pointer 8 = constantFields source index code base amount ->
  hslice NameKind (active m) (Z.to_nat (U base)) (Z.to_nat (U amount)) =
    Some (map (@decode NameKind) (map mask32 (levelArgs source index))) ->
  decCV (active m) (Z.to_nat (U pointer) + 1) = Some (headerAt source index) /\
  handleAt ExprKind (active m) (Z.to_nat (U pointer) + 5) = Some (valueAt source index).
Proof.
  intros Live Room Fields Slice.
  unfold recordWords, constantFields in Fields. cbn [seq map Z.of_nat] in Fields.
  injection Fields as Kind Name Off Cnt Ty Val Hint Height.
  assert (Here : forall i, (i < 6)%nat ->
    nth_error (active m) (Z.to_nat (U pointer) + i) =
    Some (readWord m (tier0 136) (add pointer (W (Z.of_nat i))))).
  { intros i I. apply field; lia. }
  (* Transport each word along its field equality before decoding.
     Conversion identifies the computed Z.of_nat offsets. *)
  pose proof (eq_trans (Here 1%nat ltac:(lia)) (f_equal (@Some word) Name)) as Read1.
  pose proof (eq_trans (Here 2%nat ltac:(lia)) (f_equal (@Some word) Off)) as Read2.
  pose proof (eq_trans (Here 3%nat ltac:(lia)) (f_equal (@Some word) Cnt)) as Read3.
  pose proof (eq_trans (Here 4%nat ltac:(lia)) (f_equal (@Some word) Ty)) as Read4.
  pose proof (eq_trans (Here 5%nat ltac:(lia)) (f_equal (@Some word) Val)) as Read5.
  unfold decCV, hlist, natAt, handleAt, headerAt, valueAt.
  repeat rewrite <- Nat.add_assoc. cbn [Nat.add].
  rewrite Read1, Read2, Read3, Read4, Read5. cbn [option_map].
  rewrite Slice. repeat rewrite (proj2 (Z.ltb_lt _ _) (mask_fit _)). split; reflexivity.
Qed.

Theorem invocation p fuel name allocName copyName index code s values final :
  PoolSmall (heap s) ->
  lookup p name = Some (ciFunction allocName copyName) ->
  lookup p allocName = Some allocFunction -> lookup p copyName = Some (copyFunction copyName) ->
  invoke p (exec p fuel) name [index;code] s = Ok (values,final) ->
  exists pointer, values = [pointer] /\
    U (readWord (heap final) (tier0 1) (W 129)) = U pointer + 8 /\
    ArrExt (active (heap s)) (active (heap final)) /\
    decCV (active (heap final)) (Z.to_nat (U pointer) + 1) = Some (headerAt (heap s) index) /\
    handleAt ExprKind (active (heap final)) (Z.to_nat (U pointer) + 5) = Some (valueAt (heap s) index).
Proof.
  intros Small Lookup Alloc Copy Run.
  destruct (AguaLErecCiReadback.pool p fuel name allocName copyName index code s values final
    Small Lookup Alloc Copy Run)
    as (lo & amount & base & pointer & Lo & Amount & Base & Values & Ptr & _ & Fields & Top & Earlier).
  destruct (AguaLErecParameterWords.invocation p fuel name allocName copyName index code s values final
    Small Lookup Alloc Copy Run)
    as (lo' & amount' & base' & ptr' & Lo' & Amount' & Base' & _ & _ & Params).
  rewrite <- Lo in Lo'. rewrite <- Amount in Amount'. rewrite <- Base in Base'.
  subst lo' amount' base'.
  destruct (AguaLErecCiPool.meaning p fuel name allocName copyName index code s values final
    Small Lookup Alloc Copy Run)
    as (_ & _ & _ & ptr'0 & _ & _ & _ & _ & Out & _ & _ & _ & Room & _).
  rewrite Values in Out. injection Out as Equal. subst ptr'0.
  destruct (proj2 (@invoke_sizes p (exec p fuel) name [index;code] values s final
    (fsound_exec p fuel) Run)) as [_ Sizes].
  assert (After : U pointer + 8 <= Z.of_nat (List.length (words (heap final) (tier0 136)))).
  { rewrite Sizes. exact Room. }
  pose proof (U_range amount).
  exists pointer. split; [exact Values|]. split; [exact Top|]. split.
  - apply (extend (heap s) (heap final) base Base); [lia|lia|lia|exact Earlier].
  - apply (masked_fields (heap s) (heap final) index code pointer base amount);
      [lia|exact After|exact Fields|].
    unfold levelArgs, declWord. rewrite <- Lo, <- Amount.
    apply parameter_slice; [lia|lia|exact Params].
Qed.

End AguaLEnvRecCi.
Print Assumptions AguaLEnvRecCi.invocation.
