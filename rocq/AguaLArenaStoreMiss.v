(** A free-slot result from the query's home proves absence in the logical
    cons table.  Existing nodes' reachability rules out an earlier free slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe
  AguaLArenaProbeMiss AguaLArenaStoreProbe.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe
  AguaLArenaProbeMiss AguaLArenaStoreProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStoreMiss.
Local Opaque U W add sub mul.
Lemma small_successor i : U i<1073741824 -> add i (W 1)<>W 0 /\ sub (add i (W 1)) (W 1)=i.
Proof.
  intro Small; pose proof (U_range i) as Range.
  assert (Value:U (add i (W 1))=U i+1).
  { rewrite add_unsigned,one_unsigned,Z.mod_small; [reflexivity|unfold wordModulus in *; lia]. }
  split.
  - intro Eq; apply (f_equal U) in Eq; rewrite Value,zero_unsigned in Eq; lia.
  - apply U_injective; rewrite sub_unsigned,Value,one_unsigned; replace (U i+1-1) with (U i) by lia.
    apply Z.mod_small,U_range.
Qed.
Lemma handle_index_word k (h:handle k) : U (W (index h))=index h.
Proof.
  rewrite U_W; apply Z.mod_small; pose proof (handle_index_bound k h) as Bound.
  destruct (isWide h); unfold wordModulus; lia.
Qed.
Theorem store_probe_miss A D k s eq R hash KP m t tb mt ex q qhash key j d :
  TierRelation A D k s eq R hash KP m t tb -> TierLayout s m t ->
  RecordMatch A R mt m t key -> QueryKey KP mt m t ex q ->
  (forall i,mt i=true -> hash m t i=qhash) ->
  storeProbe s m t mt ex q qhash=[W 0;W 0;j;d] -> find eq tb key=None.
Proof.
  intros Rel Layout Match Query Hash Miss.
  destruct (find eq tb key) as [h|] eqn:Find; [exfalso|reflexivity].
  destruct Rel as [Count [Cap [Room [Records [Forward [Back [SlotBounds [SlotKeys Reach]]]]]]]].
  destruct Layout as [_ [Minimum _]].
  set (i:=W (index h)).
  assert (IValue:U i=index h) by apply handle_index_word.
  assert (At:nth_error (nodes tb) (Z.to_nat (U i))=Some key) by (rewrite IValue; apply Back; exact Find).
  assert (IBound:U i<Z.of_nat (List.length (nodes tb))).
  { assert (AtBound:(Z.to_nat (U i)<List.length (nodes tb))%nat).
    { apply nth_error_Some; rewrite At; discriminate. }
    pose proof (U_range i); lia. }
  assert (Matched:mt i=true) by (apply (proj2 (Match i key (Records i key At))); reflexivity).
  destruct (Reach i IBound) as [found [Found BeforeFound]]; rewrite (Hash i Matched) in Found,BeforeFound.
  assert (Small:U i<1073741824) by (unfold nodeCapacity in Cap; destruct (wideRecords s); lia).
  destruct (small_successor i Small) as [Live Cancel].
  unfold storeProbe in Miss.
  destruct (probe_miss _ mt ex q (slotBase m t) (slotCount (slotArray s) m t)
    (slotStart (slotArray s) m t) _ (W 0) j d Miss) as [distance [J [DStep [Free Earlier]]]].
  rewrite store_probe_value,J in Free.
  destruct (Nat.lt_trichotomy found distance) as [Less|[Same|Less]].
  - destruct (Earlier found Less) as [Nonzero NoMatch]; rewrite store_probe_value in Nonzero.
    assert (Inside:U (walk (slotCount (slotArray s) m t)
      (home qhash (slotCount (slotArray s) m t)) found)<U (slotCount (slotArray s) m t)).
    { apply walk_bounded,home_bounded; lia. }
    pose proof (SlotKeys _ Inside Nonzero) as Valid; rewrite Found,Cancel in Valid.
    pose proof (proj1 (Query i _ Valid) Matched) as Key.
    unfold probeMatch in NoMatch; rewrite store_probe_key,store_probe_value,Found,Cancel,Key,X64Words.eqb_refl,Matched in NoMatch.
    destruct ex; discriminate.
  - subst found; rewrite Found in Free; contradiction (Live Free).
  - exact (BeforeFound distance Less Free).
Qed.
Print Assumptions store_probe_miss.
End AguaLArenaStoreMiss.
