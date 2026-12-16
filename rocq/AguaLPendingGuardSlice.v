(** Recover the actual parameter vector from the live VG through the
    cv_lps copy. Reuse checked allocation and vector-write theorems.
    The fresh destination cannot wrap, while every source load agrees
    with the corresponding decoded handle inside the active EREC pool. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecord
  AguaLArenaPromotionList AguaLFrontIdGet AguaLDlpCopyWords
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteInputs
  AguaLIwAlloc AguaLPinVectorWrites AguaLPinVectorCompose AguaLPinVectorMeaning
  AguaLAllocatedPinVector AguaLAllocationFrame AguaLFrontNameMeaning AguaLArenaNameStores
  AguaLPendingValueCalls AguaLPendingGuardCalls AguaCheckerIwAlloc
  AguaCheckerSourceProgram AguaCheckerSourcePart014.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecord
  AguaLArenaPromotionList AguaLFrontIdGet AguaLDlpCopyWords
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteInputs
  AguaLIwAlloc AguaLPinVectorWrites AguaLPinVectorCompose AguaLPinVectorMeaning
  AguaLAllocationFrame AguaLFrontNameMeaning AguaLArenaNameStores
  AguaLPendingValueCalls AguaLPendingGuardCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardSlice.

Lemma er_code : lookup AguaCheckerSourceProgram "er_copy" = Some AguaCheckerSourceFn0460.
Proof. reflexivity. Qed.
Lemma iw_code : lookup AguaCheckerSourceProgram "er_to_iw" = Some AguaCheckerSourceFn0467.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub set64 ld64 invoke run bound
  X64Words.eqb readWord encode decode.

Lemma header m g group :
  decVG (active m) (Z.to_nat (U g)) = Some group ->
  hslice NameKind (active m) (Z.to_nat (U (field m g 2))) (Z.to_nat (U (field m g 3))) =
    Some (cvLevels (cv group)).
Proof.
  unfold decVG. destruct (natAt (active m) (Z.to_nat (U g))) as [k|]; [|discriminate].
  destruct (decVK k) as [vk|]; [|discriminate].
  destruct (decCV (active m) (Z.to_nat (U g) + 1)%nat) as [hdr|] eqn:Header; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 5)%nat) as [v|]; [|discriminate].
  intro Read. injection Read as Old. subst group.
  unfold decCV in Header.
  replace (Z.to_nat (U g) + 1 + 1)%nat with (Z.to_nat (U g) + 2)%nat in Header by lia.
  replace (Z.to_nat (U g) + 1 + 3)%nat with (Z.to_nat (U g) + 4)%nat in Header by lia.
  destruct (handleAt NameKind (active m) (Z.to_nat (U g) + 1)%nat) as [n|]; [|discriminate].
  destruct (hlist NameKind (active m) (Z.to_nat (U g) + 2)%nat) as [ns|] eqn:Params; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 4)%nat) as [ty|]; [|discriminate].
  injection Header as Hdr. subst hdr.
  unfold hlist in Params.
  replace (Z.to_nat (U g) + 2 + 1)%nat with (Z.to_nat (U g) + 3)%nat in Params by lia.
  destruct (natAt (active m) (Z.to_nat (U g) + 2)%nat) as [o|] eqn:Offset; [|discriminate].
  destruct (natAt (active m) (Z.to_nat (U g) + 3)%nat) as [l|] eqn:Length; [|discriminate].
  rewrite <- (live_nat _ _ _ _ Offset), <- (live_nat _ _ _ _ Length) in Params.
  exact Params.
Qed.

Lemma advance source i :
  add (address source i) (W 1) = address source (Datatypes.S i).
Proof.
  rewrite !address_add, X64Words.add_assoc.
  change (W 1) with (W (Z.of_nat 1)).
  rewrite natural_add, Nat.add_1_r. reflexivity.
Qed.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma copy original source fuel :
  forall i n hs m d replies after,
    readHandles NameKind (active original) (Z.to_nat (U source)) (seq i (Z.to_nat (U n))) = Some hs ->
    words m (tier0 136) = words original (tier0 136) ->
    run AguaCheckerSourceProgram fuel "er_copy" [d;address source i;n] m = Ok (replies,after) ->
    Writes d 0 (map (@encode NameKind) hs) m after /\
    List.length hs = Z.to_nat (U n).
Proof.
  induction fuel as [|k IH]; intros i n hs m d replies after Handles Pool Call;
    destruct (@invoke_body _ _ _ _ _ _ _ _ er_code (from_run _ _ _ _ _ _ Call))
      as (sig & last & Body & _ & Final); [discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0460] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Last. subst last.
    change (State after (localsInit []) = State m (localsInit [])) in Final.
    injection Final as Same. subst after.
    apply X64Words.eqb_spec in Empty. subst n. rewrite zero_unsigned in Handles |- *.
    cbn [Z.to_nat seq readHandles] in Handles. injection Handles as Nil. subst hs.
    split; [apply done|reflexivity].
  - destruct (ld64 m (tier0 136) (address source i)) as [w|err] eqn:Load;
      reduce_body Body; [|discriminate].
    destruct (bound d (words m (tier0 200))) eqn:Room; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run AguaCheckerSourceProgram k "er_copy"
      [add d (W 1);add (address source i) (W 1);sub n (W 1)] (set64 m (tier0 200) d w))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last.
    change (State after (localsInit []) = State next (localsInit [])) in Final.
    injection Final as Same. subst next.
    rewrite (decrement _ Empty) in Handles |- *. cbn [seq readHandles] in Handles.
    destruct (handleAt NameKind (active original) (Z.to_nat (U source) + i))
      as [h|] eqn:Head; [|discriminate].
    destruct (readHandles NameKind (active original) (Z.to_nat (U source))
      (seq (Datatypes.S i) (Z.to_nat (U (sub n (W 1)))))) as [rest|] eqn:Read;
      [|discriminate].
    injection Handles as Cons. subst hs.
    assert (Word : w = encode h).
    { rewrite <- (front_id_ld64 _ _ _ _ Load), address_add.
      unfold readWord. rewrite Pool. exact (live_handle _ _ _ _ _ Head). }
    subst w. rewrite advance in Tail.
    assert (Kept : words (set64 m (tier0 200) d (encode h)) (tier0 136) =
       words original (tier0 136)).
    { rewrite words_set64_other by discriminate. exact Pool. }
    destruct (IH _ _ _ _ _ _ _ Read Kept Tail) as [Written Count].
    split.
    + apply put; [exact Room|].
      exact (shifted d 1 0 _ _ _ Written).
    + cbn [List.length]. rewrite Count. reflexivity.
Qed.

Definition Vector m off len hs after :=
  off = frontier m /\ U len = Z.of_nat (List.length hs) /\
  U off + U len <= Z.of_nat (List.length (words m (tier0 200))) /\
  U off + U len < wordModulus /\
  bound (W 200) (words m (tier0 1)) = true /\
  Writes off 0 (map (@encode NameKind) hs) (iwAllocMemory m off len) after.

Lemma allocate fuel source len hs m replies after :
  hslice NameKind (active m) (Z.to_nat (U source)) (Z.to_nat (U len)) = Some hs ->
  run AguaCheckerSourceProgram fuel "er_to_iw" [source;len] m = Ok (replies,after) ->
  replies = [frontier m;len] /\ Vector m (frontier m) len hs after.
Proof.
  intros Handles Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ iw_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0467] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [len] m) as [[bases allocated]|err]
    eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (iw_alloc_execution AguaCheckerSourceProgram k "iw_alloc" (State m (localsInit []))
    len bases (State allocated (localsInit [])) checker_iw_alloc_lookup
    (from_run _ _ _ _ _ _ Alloc)) as (base & Bases & Base & Heap & Room & Small & Header).
  change (base = frontier m) in Base.
  injection Heap as Same. subst base bases allocated. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "er_copy" [frontier m;source;len]
    (iwAllocMemory m (frontier m) len)) as [[rs next]|err] eqn:Walk;
    reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State after (localsInit []) = State next (localsInit [])) in Final.
  injection Final as Same. subst next.
  assert (Pool : words (iwAllocMemory m (frontier m) len) (tier0 136) = words m (tier0 136)).
  { unfold iwAllocMemory. apply words_set64_other. discriminate. }
  destruct (copy m source k 0 len hs _ (frontier m) rs after Handles Pool Walk)
    as [Written Count].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - rewrite Count, Z2Nat.id; [reflexivity|exact (proj1 (U_range _))].
  - exact (conj Room (conj Small (conj Header Written))).
Qed.

Theorem vector k g group m off len next :
  decVG (active m) (Z.to_nat (U g)) = Some group ->
  Slice k (add g (W 1)) m off len next ->
  Vector m off len (cvLevels (cv group)) next.
Proof.
  intros Decode (source & count & answers & Src & Len & Call & Off & Size).
  rewrite X64Words.add_assoc, one_one in Src.
  rewrite X64Words.add_assoc, one_two in Len.
  pose proof (header _ _ _ Decode) as Handles.
  unfold field in Handles.
  rewrite (front_id_ld64 _ _ _ _ Src), (front_id_ld64 _ _ _ _ Len) in Handles.
  destruct (allocate _ _ _ _ _ _ _ Handles Call) as [Replies Written].
  subst answers off len. exact Written.
Qed.

Theorem frame m off len hs next :
  Vector m off len hs next ->
  AllocationFrame m next /\ frontier next = add off len /\
  forall i h, nth_error hs i = Some h ->
    readWord next (tier0 200) (add off (W (Z.of_nat i))) = encode h.
Proof.
  intros (Base & Length & Room & Small & Header & Written).
  assert (Count : U len = Z.of_nat (List.length (map (@encode NameKind) hs))).
  { rewrite map_length. exact Length. }
  split; [exact (AguaLAllocationFrame.allocated _ _ _ _ _ Base Header Count Small Written)|].
  split; [exact (AguaLAllocatedPinVector.frontier _ _ _ _ _ Written Header)|].
  intros i h Index. apply (AguaLAllocatedPinVector.readable _ _ _ _ _ _ _ Written Count Small).
  rewrite nth_error_map, Index. reflexivity.
Qed.

Theorem names graph m off len hs next ns :
  NameStores graph m ->
  Forall2 (FrontNameMeaning m) (map (@encode NameKind) hs) ns ->
  Vector m off len hs next ->
  NamedVector next off ns.
Proof.
  intros Stores Meaning (_ & Length & _ & Small & _ & Written).
  apply (AguaLAllocatedPinVector.named graph m off len _ ns next Stores Meaning Written);
    [rewrite map_length; exact Length|exact Small].
Qed.

End AguaLPendingGuardSlice.
Print Assumptions AguaLPendingGuardSlice.copy.
Print Assumptions AguaLPendingGuardSlice.vector.
Print Assumptions AguaLPendingGuardSlice.frame.
Print Assumptions AguaLPendingGuardSlice.names.
