(** Failure paths of the actual checker promote_slice. A missing CTL
    header is a bounds error. Either allocator guard failing is an
    explicit abort. Empty slices skip the element fuel test. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaPromotionList AguaLArenaPromotionFuel AguaLArenaPromotionSlice
  AguaLArenaPersistentNameSlice AguaLCheckerPersistentNameSlice
  AguaLCheckerPersistentSlices AguaLErecAlloc AguaLErecAllocMeaning
  AguaCheckerErecAlloc AguaCheckerSourcePart041 AguaCheckerSourcePart042
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaPromotionList AguaLArenaPromotionFuel AguaLArenaPromotionSlice
  AguaLArenaPersistentNameSlice AguaLCheckerPersistentNameSlice
  AguaLCheckerPersistentSlices AguaLErecAlloc.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckerSliceGuards.
Local Opaque AguaCheckerSourceProgram U W add sub set64.

Lemma missing_word m a i :
  bound i (words m a) = false -> ld64 m a i = Error OutOfBounds.
Proof.
  unfold bound, ld64. intro Missing. apply Z.ltb_ge in Missing.
  rewrite getZ_word.
  assert (Absent : nth_error (words m a) (Z.to_nat (U i)) = None).
  { apply nth_error_None. pose proof (U_range i). lia. }
  rewrite Absent. reflexivity.
Qed.

Local Opaque bound ld64.
Lemma allocator_result p fuel m len :
  lookup p "erec_alloc" = Some allocFunction -> capacity m < wordModulus ->
  run p (Datatypes.S fuel) "erec_alloc" [len] m =
    if bound (W 129) (words m (tier0 1)) then
      if capacity m <? U (top m) + U len then Error (Aborted (W 0))
      else Ok ([top m], allocated m (top m) len)
    else Error OutOfBounds.
Proof.
  intros Code Small.
  destruct (bound (W 129) (words m (tier0 1))) eqn:Header.
  - destruct (capacity m <? U (top m) + U len) eqn:Guard.
    2: { apply Z.ltb_ge in Guard; apply allocation_run; [exact Code|lia|exact Header|exact Small|exact Guard]. }
    apply Z.ltb_lt in Guard.
    assert (Size : U (len64 m (tier0 136)) = capacity m).
    { unfold len64, capacity; rewrite U_W; apply Z.mod_small; unfold capacity in Small; lia. }
    unfold run, invoke; rewrite Code.
    cbn [allocFunction body exec allocBody step evalC evalE evalCmp evalArgs bind
      locals localsInit nth heap setLoc setHeap Nat.eqb].
    rewrite (header_load m Header).
    cbn [bind heap locals setLoc localsInit nth Nat.eqb].
    destruct (U (len64 m (tier0 136)) <? U (top m)) eqn:Top; [reflexivity|].
    apply Z.ltb_ge in Top.
    assert (Fail : (U (sub (len64 m (tier0 136)) (top m)) <? U len) = true).
    { apply Z.ltb_lt. rewrite sub_unsigned, Z.mod_small; pose proof (U_range (top m)); lia. }
    cbn [bind step evalC evalE evalCmp evalBin heap locals setLoc localsInit nth Nat.eqb].
    rewrite Fail; reflexivity.
  - unfold run, invoke; rewrite Code.
    cbn [allocFunction body exec allocBody step evalC evalE evalCmp evalArgs bind
      locals localsInit nth heap setLoc setHeap Nat.eqb].
    rewrite (missing_word _ _ _ Header); reflexivity.
Qed.

Lemma zero_element k fuel h m :
  run AguaCheckerSourceProgram (Datatypes.S fuel) (elementName k) [W 0;h] m =
  Error (Aborted (W 0)).
Proof.
  unfold run, invoke; rewrite checker_element.
  destruct k;
    cbn [elementDecl AguaCheckerSourceFn1347 AguaCheckerSourceFn1343 AguaCheckerSourceFn1340
      body exec step evalC evalE evalCmp evalArgs bind locals localsInit nth heap];
    rewrite X64Words.eqb_refl; reflexivity.
Qed.

Local Opaque run exec invoke.
Theorem checker_slice_dispatch tag fuel m local f o len :
  capacity m < wordModulus ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S fuel)))
    "promote_slice" [tag; f; o; len] (State m local) =
  if bound (W 129) (words m (tier0 1)) then
    if capacity m <? U (top m) + U len then Error (Aborted (W 0))
    else
      match promoteList AguaCheckerSourceProgram (sliceKind tag) (Datatypes.S fuel)
        (allocated m (top m) len) f o len (top m) with
      | Error e => Error e
      | Ok after => Ok ([top m],State after local)
      end
  else Error OutOfBounds.
Proof.
  intro Small.
  rewrite (promote_slice_execution _ _ _ tag f o len checker_promote_slice_lookup (checker_list _)).
  cbn [heap locals]. rewrite (allocator_result _ fuel m len checker_erec_alloc_lookup Small).
  destruct (bound (W 129) (words m (tier0 1)));
    destruct (capacity m <? U (top m) + U len); reflexivity.
Qed.

(** The distinction between zero traversal fuel and zero interpreter
    fuel is observable. With traversal fuel zero a nonempty, readable
    slice reaches the abort in its first element. The empty branch does
    not even need a readable source offset. *)
Local Transparent bound.
Theorem checker_slice_zero_traversal tag fuel m local o len :
  capacity m < wordModulus ->
  bound (W 129) (words m (tier0 1)) = true ->
  U (top m) + U len <= capacity m ->
  invoke AguaCheckerSourceProgram
    (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S (Datatypes.S fuel))))
    "promote_slice" [tag; W 0; o; len] (State m local) =
  if X64Words.eqb len (W 0) then Ok ([top m], State (allocated m (top m) len) local)
  else if U o <? capacity m then Error (Aborted (W 0)) else Error OutOfBounds.
Proof.
  intros Small Header Room.
  rewrite checker_slice_dispatch by exact Small.
  rewrite Header, (proj2 (Z.ltb_ge _ _) Room).
  cbn [promoteList]. destruct (X64Words.eqb len (W 0)); [reflexivity|].
  assert (Same : capacity (allocated m (top m) len) = capacity m).
  { unfold capacity. rewrite (proj1 (AguaLErecAllocMeaning.frame m (top m) len)). reflexivity. }
  destruct (U o <? capacity m) eqn:Read.
  - apply Z.ltb_lt in Read. rewrite in_range_read by lia. cbn [bind].
    rewrite zero_element. reflexivity.
  - rewrite missing_word; [reflexivity|].
    unfold capacity in Same. unfold bound. rewrite Same. exact Read.
Qed.
End AguaLCheckerSliceGuards.
Print Assumptions AguaLCheckerSliceGuards.checker_slice_dispatch.
Print Assumptions AguaLCheckerSliceGuards.checker_slice_zero_traversal.
