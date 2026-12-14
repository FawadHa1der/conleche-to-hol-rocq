(** Source-only F4: literal pn_find/pn_put and the exact typed memo update.
    The probe used by put is performed in its current input memory. Both
    found-key overwrite and fresh insertion, with or without actual growth,
    produce bindFront/namePromotionMemoBind. No recursive result or final
    frame is assumed. Semantic adequacy is an independent initial invariant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe AguaLArenaMemoFindCode
 AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit AguaLArenaMemoLogicalMiss
 AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
 AguaLArenaMemoValueWrite AguaLArenaMemoFreshMemory AguaLFrontIdSparseRelation
 AguaLFrontTableOverwrite AguaLFrontSparsePutHit AguaLFrontMemoPutInvoke
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaProtectedMemory
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical
 AguaLArenaNamePromotionMemoSound AguaLArenaNamePromotionMemoFrames AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe AguaLArenaMemoFindCode
 AguaLArenaMemoFindFunction AguaLArenaMemoLogicalHit AguaLArenaMemoLogicalMiss
 AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel
 AguaLArenaMemoValueWrite AguaLArenaMemoFreshMemory AguaLFrontIdSparseRelation
 AguaLFrontTableOverwrite AguaLFrontSparsePutHit AguaLFrontMemoPutInvoke
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaProtectedMemory
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical
 AguaLArenaNamePromotionMemoSound AguaLArenaNamePromotionMemoFrames.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionMemoCalls.

Theorem pn_find_literal : exactMemoFind namePromotionMemoSchema=AguaCheckerSourceFn1310.
Proof. reflexivity. Qed.
Theorem pn_put_literal : exactMemoPut namePromotionMemoSchema(memoGrowBlock namePromotionMemoSchema)=AguaCheckerSourceFn1311.
Proof. reflexivity. Qed.

Lemma name_memo_model_cases m(key:handle NameKind) :
 memoFindModel namePromotionMemoSchema m(encode key)(W 0)=[] \/
 exists slot steps,memoFindModel namePromotionMemoSchema m(encode key)(W 0)=[W 0;slot;steps] \/
 memoFindModel namePromotionMemoSchema m(encode key)(W 0)=[W 1;slot;steps].
Proof. unfold memoFindModel;apply memo_probe_outcome. Qed.
Lemma name_memo_model_hit m memo key slot steps :
 NamePromotionMemoPhysical m memo ->
 memoFindModel namePromotionMemoSchema m(encode key)(W 0)=[W 1;slot;steps] ->
 exists result,memo key=Some result /\ memoValue namePromotionMemoSchema m slot=encode result.
Proof.
 intros Physical Probe.
 destruct(memo_model_hit(handle NameKind)(handle NameKind)namePromotionMemoSchema
  namePromotionMemoCodec NamePromotionMemoValue m memo(encode key)(W 0)slot steps
  Physical(name_memo_key_allowed key)Probe)as[result[Hit Value]].
 change(memo(decode(encode key))=Some result)in Hit;rewrite decode_encode in Hit.
 exists result;split;assumption.
Qed.
Lemma name_memo_model_miss m memo key slot steps :
 NamePromotionMemoPhysical m memo ->
 memoFindModel namePromotionMemoSchema m(encode key)(W 0)=[W 0;slot;steps] -> memo key=None.
Proof.
 intros Physical Probe.
 pose proof(memo_model_miss(handle NameKind)(handle NameKind)namePromotionMemoSchema
  namePromotionMemoCodec NamePromotionMemoValue m memo(encode key)(W 0)slot steps
  Physical(conj(name_memo_encoded_fit key)eq_refl)Probe)as Miss.
 change(memo(decode(encode key))=None)in Miss;rewrite decode_encode in Miss;exact Miss.
Qed.

Theorem pn_find_actual p fuel state key values final memo :
 lookup p "pn_find"=Some AguaCheckerSourceFn1310 ->
 NamePromotionMemoPhysical(heap state)memo ->
 invoke p(exec p fuel)"pn_find"[encode key;W 0]state=Ok(values,final) ->
 final=state /\ exists slot steps,
 (values=[W 0;slot;steps] /\ memo key=None) \/
 (values=[W 1;slot;steps] /\ exists result,memo key=Some result /\
  memoValue namePromotionMemoSchema(heap state)slot=encode result).
Proof.
 intros Lookup Physical Run;rewrite <-pn_find_literal in Lookup.
 destruct(memo_find_invoke p "pn_find" namePromotionMemoSchema fuel state(encode key)(W 0)values final Lookup Run)
  as[Values[Memory Nonempty]].
 split;[exact Memory|].
 destruct(name_memo_model_cases(heap state)key)as[Empty|[slot[steps[Miss|Hit]]]].
 - rewrite Empty in Values;contradiction.
 - exists slot,steps;left;split;[rewrite Values;exact Miss|].
   exact(name_memo_model_miss(heap state)memo key slot steps Physical Miss).
 - exists slot,steps;right;split;[rewrite Values;exact Hit|].
   exact(name_memo_model_hit(heap state)memo key slot steps Physical Hit).
Qed.

Theorem pn_find_sound_hit st memo p fuel state key slot steps final :
 NamePromotionMemoSound st memo -> NamePromotionMemoPhysical(heap state)memo ->
 lookup p "pn_find"=Some AguaCheckerSourceFn1310 ->
 invoke p(exec p fuel)"pn_find"[encode key;W 0]state=Ok([W 1;slot;steps],final) ->
 final=state /\ exists result,memo key=Some result /\
 memoValue namePromotionMemoSchema(heap state)slot=encode result /\ NamePromotionMemoEntry st key result.
Proof.
 intros Sound Physical Lookup Run;rewrite <-pn_find_literal in Lookup.
 destruct(memo_find_invoke p "pn_find" namePromotionMemoSchema fuel state(encode key)(W 0)
  [W 1;slot;steps]final Lookup Run)as[Probe[Memory Nonempty]].
 split;[exact Memory|].
 destruct(name_memo_model_hit(heap state)memo key slot steps Physical(eq_sym Probe))as[result[Hit Value]].
 exists result;split;[exact Hit|split;[exact Value|exact(Sound key result Hit)]].
Qed.

Definition NameMemoPutEffect m(key result:handle NameKind)found slot final : Prop :=
 (found=W 1 /\ final=memoSetValue namePromotionMemoSchema m slot(encode result)) \/
 (found=W 0 /\ exists before newslot count,
  final=memoFreshMemory namePromotionMemoSchema before newslot(memoStamp namePromotionMemoSchema before)
   (encode key)(W 0)(encode result)count /\
  (before=m \/ exists moved,memoGrowAt namePromotionMemoSchema(memoStamp namePromotionMemoSchema m)
   (memoBase namePromotionMemoSchema m)(memoCount namePromotionMemoSchema m)m=Some(before,moved))).

Lemma name_memo_put_effect_frame m key result found slot final :
 NameMemoPutEffect m key result found slot final -> NameMemoWriteFrame m final.
Proof.
 intros[[Flag Memory]|[Flag[before[newslot[count[Memory Growth]]]]]];rewrite Memory.
 - apply name_memo_value_frame.
 - destruct Growth as[Same|[moved Growth]].
   + rewrite Same;apply name_memo_fresh_frame.
   + eapply store_frame_trans;[eapply name_memo_grow_at_frame;exact Growth|apply name_memo_fresh_frame].
Qed.

Theorem pn_put_actual p fuel state key result found slot steps values final memo :
 lookup p "pn_put"=Some AguaCheckerSourceFn1311 -> NamePromotionMemoPhysical(heap state)memo ->
 memoFindModel namePromotionMemoSchema(heap state)(encode key)(W 0)=[found;slot;steps] ->
 invoke p(exec p fuel)"pn_put"[encode key;W 0;encode result;found;slot]state=Ok(values,final) ->
 values=[W 0] /\ locals final=locals state /\
 NamePromotionMemoPhysical(heap final)(namePromotionMemoBind memo key result) /\
 NameMemoPutEffect(heap state)key result found slot(heap final) /\ NameMemoWriteFrame(heap state)(heap final).
Proof.
 intros Lookup Physical Probe Run;rewrite <-pn_put_literal in Lookup.
 pose proof(name_memo_physical_to_front(heap state)memo Physical)as Sparse.
 destruct(name_memo_model_cases(heap state)key)as[Empty|[whereFound[distance[Miss|Hit]]]].
 - rewrite Probe in Empty;discriminate.
 - rewrite Probe in Miss;injection Miss as Flag Slot Steps;subst found whereFound distance.
   destruct(front_memo_put_fresh_invoke p fuel "pn_put" namePromotionMemoSchema state(encode key)(encode result)
    slot steps values final(namePromotionMemoWords memo)Lookup ltac:(discriminate)Sparse
    (name_memo_key_allowed key)(name_memo_encoded_fit result)Probe Run)
    as[Values[Locals[After[before[newslot[count[Memory Growth]]]]]]].
   assert(Effect:NameMemoPutEffect(heap state)key result(W 0)slot(heap final)).
   { right;split;[reflexivity|exists before,newslot,count;split;assumption]. }
   split;[exact Values|split;[exact Locals|split]].
   + apply name_memo_physical_bind_from_front;exact After.
   + split;[exact Effect|eapply name_memo_put_effect_frame;exact Effect].
 - rewrite Probe in Hit;injection Hit as Flag Slot Steps;subst found whereFound distance.
   destruct(front_sparse_put_hit p fuel "pn_put" namePromotionMemoSchema(memoGrowBlock namePromotionMemoSchema)
    state(encode key)(encode result)slot steps values final(namePromotionMemoWords memo)
    Lookup ltac:(discriminate)Sparse(name_memo_key_allowed key)(name_memo_encoded_fit result)Probe Run)
    as[Values[Locals[Memory After]]].
   assert(Effect:NameMemoPutEffect(heap state)key result(W 1)slot(heap final)).
   { left;split;[reflexivity|exact Memory]. }
   split;[exact Values|split;[exact Locals|split]].
   + apply name_memo_physical_bind_from_front;exact After.
   + split;[exact Effect|eapply name_memo_put_effect_frame;exact Effect].
Qed.

(** This is the fresh SECOND probe/put pair. Its input state is whatever
    actual earlier work produced; no first-probe slot or miss is reused. *)
Theorem pn_find_put_actual p findFuel putFuel state key result found slot steps probed values final memo :
 lookup p "pn_find"=Some AguaCheckerSourceFn1310 -> lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 NamePromotionMemoPhysical(heap state)memo ->
 invoke p(exec p findFuel)"pn_find"[encode key;W 0]state=Ok([found;slot;steps],probed) ->
 invoke p(exec p putFuel)"pn_put"[encode key;W 0;encode result;found;slot]probed=Ok(values,final) ->
 probed=state /\ values=[W 0] /\ locals final=locals state /\
 NamePromotionMemoPhysical(heap final)(namePromotionMemoBind memo key result) /\
 NameMemoPutEffect(heap state)key result found slot(heap final) /\ NameMemoWriteFrame(heap state)(heap final) /\
 (forall graph,NameStores graph(heap state) -> NameStores graph(heap final)) /\
 (NameStringSlices(heap state) -> NameStringSlices(heap final)) /\
 (PoolOK(heap state) -> PoolOK(heap final)) /\ PoolSlKeep(heap state)(heap final).
Proof.
 intros Find Put Physical FindRun PutRun;rewrite <-pn_find_literal in Find.
 destruct(memo_find_invoke p "pn_find" namePromotionMemoSchema findFuel state(encode key)(W 0)
  [found;slot;steps]probed Find FindRun)as[Probe[State Nonempty]].
 subst probed.
 destruct(pn_put_actual p putFuel state key result found slot steps values final memo Put Physical(eq_sym Probe)PutRun)
  as[Values[Locals[After[Effect Frame]]]].
 split;[reflexivity|split;[exact Values|split;[exact Locals|split;[exact After|split;[exact Effect|split;[exact Frame|]]]]]].
 split;[intros graph Stores;exact(name_memo_name_stores graph(heap state)(heap final)Frame Stores)|].
 split;[apply name_memo_name_slices;exact Frame|split].
 - apply name_memo_pool_ok;exact Frame.
 - apply name_memo_pool_keep;exact Frame.
Qed.

End AguaLArenaNamePromotionMemoCalls.
Print Assumptions AguaLArenaNamePromotionMemoCalls.pn_find_literal.
Print Assumptions AguaLArenaNamePromotionMemoCalls.pn_put_literal.
Print Assumptions AguaLArenaNamePromotionMemoCalls.name_memo_model_cases.
Print Assumptions AguaLArenaNamePromotionMemoCalls.name_memo_model_hit.
Print Assumptions AguaLArenaNamePromotionMemoCalls.name_memo_model_miss.
Print Assumptions AguaLArenaNamePromotionMemoCalls.pn_find_actual.
Print Assumptions AguaLArenaNamePromotionMemoCalls.pn_find_sound_hit.
Print Assumptions AguaLArenaNamePromotionMemoCalls.name_memo_put_effect_frame.
Print Assumptions AguaLArenaNamePromotionMemoCalls.pn_put_actual.
Print Assumptions AguaLArenaNamePromotionMemoCalls.pn_find_put_actual.
