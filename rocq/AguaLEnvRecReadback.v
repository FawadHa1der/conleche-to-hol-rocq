(** Follow the actual erec_vg allocation. The original CI header and value
    move to offsets 1 through 5 of the new group. Its level-parameter slice
    still points into the old prefix. All reads are checked against the live
    EREC array, including the ones that would otherwise return default zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleBitOps
  AguaLArenaMemory AguaLBceState AguaLErecAlloc AguaLErecAllocMeaning
  AguaLErecVgCode AguaLErecVgReadback AguaLErecVgPool AguaLErecStoredFields
  AguaLErecVgRecordReadback AguaLEnvRec.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaHandleBitOps
  AguaLArenaMemory AguaLBceState AguaLErecAlloc AguaLErecAllocMeaning
  AguaLErecVgCode AguaLErecVgReadback AguaLErecStoredFields AguaLEnvRec.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvRecReadback.

Definition active m := firstn (Z.to_nat (U (readWord m (tier0 1) (W 129))))
  (words m (tier0 136)).
Local Opaque U W add set64 decode.

Lemma present m w :
  U w < U (readWord m (tier0 1) (W 129)) ->
  U w < Z.of_nat (List.length (words m (tier0 136))) ->
  nth_error (active m) (Z.to_nat (U w)) = Some (readWord m (tier0 136) w).
Proof.
  intros Live Room. pose proof (U_range w).
  unfold active. rewrite (read_word_nat m (tier0 136) w). unfold readAt. rewrite nth_error_firstn.
  assert (Inside : (Z.to_nat (U w) <? Z.to_nat (U (readWord m (tier0 1) (W 129))))%nat = true).
  { apply Nat.ltb_lt. lia. }
  rewrite Inside.
  destruct (nth_error (words m (tier0 136)) (Z.to_nat (U w))) as [v|] eqn:E; [reflexivity|].
  apply nth_error_None in E. lia.
Qed.

Local Opaque readWord.
Lemma extend before after base :
  base = readWord before (tier0 1) (W 129) ->
  U base <= U (readWord after (tier0 1) (W 129)) ->
  U base <= Z.of_nat (List.length (words before (tier0 136))) ->
  U base <= Z.of_nat (List.length (words after (tier0 136))) ->
  PreservesBelow before after base -> ArrExt (active before) (active after).
Proof.
  intros Base Top Old New Below i v Read.
  assert (Within : Z.of_nat i < U base).
  { assert (Inside : (i < List.length (active before))%nat).
    { apply nth_error_Some. rewrite Read. discriminate. }
    unfold active in Inside. rewrite firstn_length, <- Base in Inside.
    pose proof (U_range base). lia. }
  set (w := W (Z.of_nat i)).
  assert (Address : U w = Z.of_nat i).
  { unfold w. apply word_constant_value. pose proof (U_range base). lia. }
  assert (Index : Z.to_nat (U w) = i) by (rewrite Address, Nat2Z.id; reflexivity).
  rewrite <- Index in Read |- *.
  rewrite (present after w ltac:(lia) ltac:(lia)), (Below w ltac:(lia)).
  rewrite (present before w ltac:(rewrite <- Base; lia) ltac:(lia)) in Read.
  exact Read.
Qed.

Lemma field m base (i : nat) :
  (i < 6)%nat ->
  U base + 6 <= U (readWord m (tier0 1) (W 129)) ->
  U base + 6 <= Z.of_nat (List.length (words m (tier0 136))) ->
  nth_error (active m) (Z.to_nat (U base) + i) =
  Some (readWord m (tier0 136) (add base (W (Z.of_nat i)))).
Proof.
  intros Field Top Room. pose proof (U_range base).
  pose proof (U_range (readWord m (tier0 1) (W 129))).
  assert (Address : U (add base (W (Z.of_nat i))) = U base + Z.of_nat i).
  { apply (AguaLErecStoredFields.address base 6); lia. }
  replace (Z.to_nat (U base) + i)%nat with (Z.to_nat (U (add base (W (Z.of_nat i))))) by lia.
  apply present; lia.
Qed.

(** The kind word is new. The next five words are exact copies. *)
Lemma copied before after base pointer code :
  base = readWord before (tier0 1) (W 129) ->
  U pointer + 8 <= U base ->
  U (readWord after (tier0 1) (W 129)) = U base + 6 ->
  U base + 6 <= Z.of_nat (List.length (words before (tier0 136))) ->
  U base + 6 <= Z.of_nat (List.length (words after (tier0 136))) ->
  recordWords after base 6 = groupFields before pointer code ->
  nth_error (active after) (Z.to_nat (U base)) = Some code /\
  forall i, (1 <= i <= 5)%nat ->
    nth_error (active after) (Z.to_nat (U base) + i) =
    nth_error (active before) (Z.to_nat (U pointer) + i).
Proof.
  intros Base Owned Top Old New Fields.
  unfold recordWords, groupFields in Fields. cbn [seq map Z.of_nat] in Fields.
  injection Fields as K N O C T V.
  split.
  - rewrite <- (Nat.add_0_r (Z.to_nat (U base))).
    rewrite field by lia. exact (f_equal (@Some word) K).
  - intros i I.
    rewrite (field after base i) by lia.
    rewrite (field before pointer i) by (try rewrite <- Base; lia).
    apply f_equal.
    destruct i as [|[|[|[|[|[|i]]]]]]; try lia; cbn [Z.of_nat]; assumption.
Qed.

Lemma copy_decode (a b : list word) (src dst : nat) code vk header val :
  ArrExt a b ->
  nth_error b dst = Some code ->
  (forall i, (1 <= i <= 5)%nat -> nth_error b (dst + i) = nth_error a (src + i)) ->
  decVK (Z.to_nat (U code)) = Some vk ->
  decCV a (src + 1) = Some header ->
  handleAt ExprKind a (src + 5) = Some val ->
  decVG b dst = Some (VG vk header val).
Proof.
  intros Ext Kind Copy VK Header Val.
  assert (Tag : natAt b dst = Some (Z.to_nat (U code))).
  { unfold natAt. rewrite Kind. reflexivity. }
  assert (Body : handleAt ExprKind b (dst + 5) = Some val).
  { unfold handleAt in Val |- *. rewrite Copy by lia. exact Val. }
  unfold decVG. rewrite Tag, VK, Body.
  revert Header. unfold decCV, hlist, natAt, handleAt.
  repeat rewrite <- Nat.add_assoc.
  repeat rewrite Copy by lia.
  destruct (nth_error a (src + 1)) as [name|]; [|discriminate].
  destruct (U name <? hmodulus); [|discriminate].
  destruct (nth_error a (src + (1 + 1))) as [off|]; [|discriminate].
  destruct (nth_error a (src + (1 + (1 + 1)))) as [cnt|]; [|discriminate].
  cbn [option_map].
  destruct (hslice NameKind a (Z.to_nat (U off)) (Z.to_nat (U cnt))) as [levels|] eqn:Slice;
    [|discriminate].
  rewrite (hslice_ext _ _ _ _ _ _ Ext Slice).
  destruct (nth_error a (src + (1 + 3))) as [ty|]; [|discriminate].
  destruct (U ty <? hmodulus); [|discriminate].
  intro Header. injection Header as HeaderEq. subst header. reflexivity.
Qed.

Theorem invocation p fuel name allocName pointer code s values final :
  PoolSmall (heap s) ->
  lookup p name = Some (vgFunction allocName) -> lookup p allocName = Some allocFunction ->
  U pointer + 8 <= U (readWord (heap s) (tier0 1) (W 129)) ->
  invoke p (exec p fuel) name [pointer;code] s = Ok (values,final) ->
  exists base, values = [base] /\ base = readWord (heap s) (tier0 1) (W 129) /\
    ArrExt (active (heap s)) (active (heap final)) /\
    (forall vk header val,
      decVK (Z.to_nat (U code)) = Some vk ->
      decCV (active (heap s)) (Z.to_nat (U pointer) + 1) = Some header ->
      handleAt ExprKind (active (heap s)) (Z.to_nat (U pointer) + 5) = Some val ->
      decVG (active (heap final)) (Z.to_nat (U base)) = Some (VG vk header val)).
Proof.
  intros Small Lookup Alloc Owned Run.
  destruct (AguaLErecVgRecordReadback.meaning p fuel name allocName pointer code s values final
    Small Lookup Alloc Owned Run) as (base & Base & Values & NoWrap & Fields & Top & Below).
  destruct (AguaLErecVgPool.meaning p fuel name allocName pointer code s values final
    Small Lookup Alloc Owned Run) as (other & Other & _ & Room & Heap & _).
  rewrite <- Base in Other. subst other.
  assert (RoomAfter : U base + 6 <= Z.of_nat (List.length (words (heap final) (tier0 136)))).
  { rewrite Heap. unfold frozenMemory, allocated. cbn [fold_left]. rewrite !size_set64. exact Room. }
  pose proof (extend (heap s) (heap final) base Base ltac:(lia) ltac:(lia) ltac:(lia) Below) as Ext.
  rewrite <- Base in Owned.
  destruct (copied _ _ _ _ _ Base Owned Top Room RoomAfter Fields) as [Kind Copy].
  exists base. split; [exact Values|]. split; [exact Base|]. split; [exact Ext|].
  intros vk header val. exact (copy_decode _ _ _ _ _ vk header val Ext Kind Copy).
Qed.

End AguaLEnvRecReadback.
Print Assumptions AguaLEnvRecReadback.invocation.
