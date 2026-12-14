(** Persistent name slices in the assembled L checker. Each input word
    represents a live persistent handle in the initial typed store. The
    copied word and the original both decode to its canonical Syntax.Name
    after execution. These are L-level heap and interpreter results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelColumnCode
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
  AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionReaders
  AguaLErecAlloc AguaLErecGraphFrame AguaLArenaPromotionFuel AguaLArenaPersistentNameSlice
  AguaCheckerSourcePart042 AguaCheckerSourceProgram AguaCheckerErecAlloc.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelColumnCode
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
  AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionReaders
  AguaLErecAlloc AguaLArenaPromotionFuel AguaLArenaPersistentNameSlice.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckerPersistentNameSlice.

(** The allocator lookup is already computed in AguaCheckerErecAlloc. *)
Lemma checker_promote_slice_lookup :
  lookup AguaCheckerSourceProgram "promote_slice" = Some AguaCheckerSourceFn1356.
Proof. vm_compute; reflexivity. Qed.

Lemma checker_promote_n_list_lookup :
  lookup AguaCheckerSourceProgram "promote_n_list" = Some AguaCheckerSourceFn1348.
Proof. vm_compute; reflexivity. Qed.

Lemma checker_promote_n_lookup :
  lookup AguaCheckerSourceProgram "promote_n" = Some AguaCheckerSourceFn1347.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke U W readWord.

Definition persistentInputs st m o len :=
  forall i, U o <= U i < U o + U len ->
    exists h, NLive st h /\ persistent h = true /\ readWord m (tier0 136) i = encode h.

Lemma persistent_inputs_tier st m o len :
  NameStores (nStoreGraph st) m -> persistentInputs st m o len ->
  tierZeroWords m o (Z.to_nat (U len)).
Proof.
  intros Stores Inputs i Inside.
  rewrite Z2Nat.id in Inside by exact (proj1 (U_range len)).
  destruct (Inputs i Inside) as [h [[node View] [Pers Read]]].
  destruct (name_arm_typed_read st m h node Stores View)
    as [_ [_ [_ [_ [_ [Tier _]]]]]].
  unfold persistent in Pers; apply Z.eqb_eq in Pers.
  rewrite Read, Tier, Pers; reflexivity.
Qed.

Lemma slice_frame m len after :
  otherArrays (allocated m (top m) len) after ->
  outside (allocated m (top m) len) (top m) (Z.to_nat (U len)) after ->
  AguaLErecGraphFrame.Frame m after.
Proof.
  intros Arrays Outside.
  eapply AguaLErecGraphFrame.frame_trans;
    [exact (AguaLErecGraphFrame.allocation m (top m) len)|].
  constructor.
  - rewrite (Arrays (tier0 1) ltac:(discriminate)); reflexivity.
  - intros index _; apply Outside; left; discriminate.
  - intros a _ Other; exact (Arrays a Other).
Qed.

Definition sameNameAt st m after i j :=
  exists h name,
    NLive st h /\ persistent h = true /\
    readWord m (tier0 136) i = encode h /\
    readWord after (tier0 136) i = encode h /\
    readWord after (tier0 136) j = encode h /\
    nDenote st h = Some name /\
    denoteMemorySyntaxName m (Datatypes.S (nNodeCount st))
      (readWord m (tier0 136) i) = Some name /\
    denoteMemorySyntaxName after (Datatypes.S (nNodeCount st))
      (readWord after (tier0 136) i) = Some name /\
    denoteMemorySyntaxName after (Datatypes.S (nNodeCount st))
      (readWord after (tier0 136) j) = Some name.

(** No code lookup, tier-bit test, successful execution, post-store
    invariant or decoded name needs to be supplied by the caller. *)
Theorem checker_persistent_name_slice st rank fuel m local f o len :
  NameStores (nStoreGraph st) m -> NRankAt st rank -> NStoreNumbersFit st ->
  persistentInputs st m o len ->
  bound (W 129) (words m (tier0 1)) = true ->
  capacity m < wordModulus ->
  U o + U len <= U (top m) -> U (top m) + U len <= capacity m ->
  f <> W 0 -> (1 + Z.to_nat (U len) < fuel)%nat ->
  exists after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S fuel))
      "promote_slice" [W 0; f; o; len] (State m local) = Ok ([top m], State after local) /\
    U (top after) = U (top m) + U len /\
    AguaLErecGraphFrame.Frame m after /\ NameStores (nStoreGraph st) after /\
    (forall i, U i < U (top m) ->
      readWord after (tier0 136) i = readWord m (tier0 136) i) /\
    (forall d, 0 <= d < U len ->
      sameNameAt st m after (W (U o + d)) (W (U (top m) + d))).
Proof.
  intros Stores Rank Fits Inputs Header Small Source Room Fuel Budget.
  destruct (persistent_name_slice AguaCheckerSourceProgram fuel m local f o len
    checker_promote_slice_lookup checker_erec_alloc_lookup checker_promote_n_list_lookup
    checker_promote_n_lookup Header Small Source Room
    (persistent_inputs_tier st m o len Stores Inputs) Fuel Budget)
    as [after [Run [Top [Prefix [Arrays [Outside Copy]]]]]].
  pose proof (slice_frame m len after Arrays Outside) as Frame.
  pose proof (AguaLErecGraphFrame.name_stores (nStoreGraph st) m after Frame Stores) as Final.
  exists after; split; [exact Run|split; [exact Top|split; [exact Frame|]]].
  split; [exact Final|split; [exact Prefix|]].
  intros d Range.
  set (i := W (U o + d)); set (j := W (U (top m) + d)).
  assert (Src : U i = U o + d).
  { unfold i; rewrite U_W; apply Z.mod_small; pose proof (U_range o);
      pose proof (U_range (top m)); lia. }
  assert (Dst : U j = U (top m) + d).
  { unfold j; rewrite U_W; apply Z.mod_small; pose proof (U_range (top m)); lia. }
  destruct (Inputs i ltac:(lia)) as [h [Live [Pers Read]]].
  destruct (n_denote_live st rank h Rank Live) as [name Meaning].
  assert (Original : readWord after (tier0 136) i = encode h).
  { rewrite Prefix by lia; exact Read. }
  assert (Written : readWord after (tier0 136) j = encode h).
  { assert (Inside : U o <= U i < U o + Z.of_nat (Z.to_nat (U len))).
    { rewrite Z2Nat.id by exact (proj1 (U_range len)); lia. }
    rewrite (Copy i j Inside ltac:(lia)); exact Read. }
  exists h,name; split; [exact Live|split; [exact Pers|]].
  rewrite Read, Original, Written, (n_denote_memory st m h Fits Stores),
    (n_denote_memory st after h Fits Final), Meaning.
  repeat split.
Qed.

End AguaLCheckerPersistentNameSlice.
Print Assumptions AguaLCheckerPersistentNameSlice.checker_persistent_name_slice.
