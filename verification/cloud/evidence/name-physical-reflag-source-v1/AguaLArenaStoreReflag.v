(** Source-only exact CTL[1] reflagging for the unchanged full StoreRelation.
    The old StoreObservation API requires whole control-array equality.
    This separately named observation records the cells actually read by
    the full relation: control length, generation base, the two count cells,
    and the separate record/slot arrays. The flag equation is kept separate.

    The exact store below derives its CTL[1] bound from the original full
    relation and SchemaWF. Persistent and scratch tables are both retained;
    only the physical word and the relation's explicit mode parameter change.
    No invariant is weakened, and no typed NWF or scratch reset is claimed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
 AguaLArenaRelation AguaLArenaWriteRecord AguaLArenaWriteRecordValue.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
 AguaLArenaWriteRecord AguaLArenaWriteRecordValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStoreReflag.

Definition reflagMemory m w := set64 m(tier0 1)(W 1)w.

Lemma reflag_generation_not_one : W 62<>W 1.
Proof. discriminate. Qed.

Record StoreReflagObservation schema m mf : Prop := {
 reflag_observed_control_size :
  List.length(words mf(tier0 1))=List.length(words m(tier0 1));
 reflag_observed_generation : readWord mf(tier0 1)(W 62)=readWord m(tier0 1)(W 62);
 reflag_observed_count_low : count schema mf(W 0)=count schema m(W 0);
 reflag_observed_count_high : count schema mf(W 1)=count schema m(W 1);
 reflag_observed_arrays : forall t,
  words mf(tierA(recordArray schema)t)=words m(tierA(recordArray schema)t) /\
  words mf(tierA(slotArray schema)t)=words m(tierA(slotArray schema)t)
}.
Local Opaque word byte U W add mul sub.

Theorem reflag_words_other m w a : a<>tier0 1 ->
 words(reflagMemory m w)a=words m a.
Proof. intro Other;unfold reflagMemory;apply words_set64_other;exact Other. Qed.

Theorem reflag_control_other m w i : i<>W 1 ->
 readWord(reflagMemory m w)(tier0 1)i=readWord m(tier0 1)i.
Proof.
 intro Other;unfold reflagMemory;apply read_word_set64_index.
 intro Same;apply Other;symmetry;exact Same.
Qed.

Theorem reflag_size m w a :
 List.length(words(reflagMemory m w)a)=List.length(words m a).
Proof. unfold reflagMemory;apply size_set64. Qed.

Theorem reflag_bytes m w : bytes(reflagMemory m w)=bytes m.
Proof. unfold reflagMemory;reflexivity. Qed.

Theorem reflag_globals m w : globals(reflagMemory m w)=globals m.
Proof. unfold reflagMemory;reflexivity. Qed.

Theorem reflag_flag_read m w : bound(W 1)(words m(tier0 1))=true ->
 readWord(reflagMemory m w)(tier0 1)(W 1)=w.
Proof. intro Bound;unfold reflagMemory;apply read_word_here;exact Bound. Qed.

(** This is the full relation's own room premise, not a new store-bound
    assumption at the exact reflag entry point. *)
Theorem reflag_store_bound A D kind schema eq R hash KP m on persistent scratch :
 SchemaWF schema -> StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
 bound(W 1)(words m(tier0 1))=true.
Proof.
 intros WF [[Room Base] Rest].
 pose proof(count_bounds schema WF)as Count.
 unfold bound;apply Z.ltb_lt;rewrite one_unsigned;lia.
Qed.

Theorem reflag_count schema m w t : SchemaWF schema -> (t=W 0 \/ t=W 1) ->
 count schema(reflagMemory m w)t=count schema m t.
Proof.
 intros WF [Zero|One];subst t;unfold count.
 - rewrite add_zero;apply reflag_control_other.
   exact(proj1(proj2(proj2(count_reserved schema WF)))).
 - apply reflag_control_other.
   exact(proj2(proj2(proj2(count_reserved schema WF)))).
Qed.

Theorem reflag_record_array schema m w t : SchemaWF schema ->
 words(reflagMemory m w)(tierA(recordArray schema)t)=words m(tierA(recordArray schema)t).
Proof.
 intro WF;apply reflag_words_other;intro Same.
 apply(f_equal arr)in Same;cbn[tierA tier0 arr]in Same.
 exact(records_ctl_distinct schema WF Same).
Qed.

Theorem reflag_slot_array schema m w t : SchemaWF schema ->
 words(reflagMemory m w)(tierA(slotArray schema)t)=words m(tierA(slotArray schema)t).
Proof.
 intro WF;apply reflag_words_other;intro Same.
 apply(f_equal arr)in Same;cbn[tierA tier0 arr]in Same.
 exact(slots_ctl_distinct schema WF Same).
Qed.

Theorem reflag_field schema m w t i f : SchemaWF schema ->
 field schema(reflagMemory m w)t i f=field schema m t i f.
Proof.
 intro WF;unfold field,readWord;rewrite(reflag_record_array schema m w t WF);reflexivity.
Qed.

Theorem exact_reflag_observation schema m w : SchemaWF schema ->
 StoreReflagObservation schema m(reflagMemory m w).
Proof.
 intro WF;constructor.
 - apply reflag_size.
 - apply reflag_control_other.
   exact reflag_generation_not_one.
 - apply reflag_count;[exact WF|left;reflexivity].
 - apply reflag_count;[exact WF|right;reflexivity].
 - intro t;split;[apply reflag_record_array|apply reflag_slot_array];exact WF.
Qed.

Theorem reflag_observed_count schema m mf t : StoreReflagObservation schema m mf ->
 (t=W 0 \/ t=W 1) -> count schema mf t=count schema m t.
Proof.
 intros Obs [Zero|One];subst t;
 [exact(reflag_observed_count_low _ _ _ Obs)|exact(reflag_observed_count_high _ _ _ Obs)].
Qed.

Theorem reflag_observed_field schema m mf t i f : StoreReflagObservation schema m mf ->
 field schema mf t i f=field schema m t i f.
Proof.
 intro Obs;unfold field,readWord;rewrite(proj1(reflag_observed_arrays _ _ _ Obs t));reflexivity.
Qed.

Theorem reflag_observed_slot_count schema m mf t : StoreReflagObservation schema m mf ->
 slotCount(slotArray schema)mf t=slotCount(slotArray schema)m t.
Proof.
 intro Obs;unfold slotCount,readWord;rewrite(proj2(reflag_observed_arrays _ _ _ Obs t));reflexivity.
Qed.

Theorem reflag_observed_slot schema m mf t j : StoreReflagObservation schema m mf ->
 slotValue schema mf t j=slotValue schema m t j /\
 slotKey schema mf t j=slotKey schema m t j.
Proof.
 intro Obs;unfold slotValue,slotKey,slotAddress,slotStart,slotOffset,slotBase.
 rewrite(reflag_observed_generation _ _ _ Obs).
 unfold readWord;rewrite(proj2(reflag_observed_arrays _ _ _ Obs t));split;reflexivity.
Qed.

Theorem reflag_observed_layout schema m mf t : StoreReflagObservation schema m mf ->
 TierLayout schema m t -> TierLayout schema mf t.
Proof.
 intros Obs Layout;unfold TierLayout,slotCount,slotOffset,readWord in *.
 rewrite(proj2(reflag_observed_arrays _ _ _ Obs t));exact Layout.
Qed.

(** Transport uses only the two real tier-count cases. Arbitrary t can
    wrap countAddress+t onto CTL[1], so no all-t count frame is asserted. *)
Theorem reflag_observed_tier A D kind schema eq R hash KP m mf t tb :
 StoreReflagObservation schema m mf -> (t=W 0 \/ t=W 1) ->
 (forall i a,R m t i a -> R mf t i a) ->
 (forall i,hash mf t i=hash m t i) ->
 (forall i key,KP m t i key -> KP mf t i key) ->
 TierRelation A D kind schema eq R hash KP m t tb ->
 TierRelation A D kind schema eq R hash KP mf t tb.
Proof.
 intros Obs Tier RecordsPost Hash KeysPost
   [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
 unfold TierRelation;rewrite(reflag_observed_count schema m mf t Obs Tier),
   (proj1(reflag_observed_arrays _ _ _ Obs t)).
 split;[exact Count|split;[exact Cap|split;[exact Room|split]]].
 - intros i a At;apply RecordsPost,Records;exact At.
 - split;[exact Forward|split;[exact Back|]].
   unfold SlotsOK;rewrite(reflag_observed_slot_count schema m mf t Obs);split.
   + intros j J;rewrite(proj1(reflag_observed_slot schema m mf t j Obs));exact(Bounds j J).
   + split.
     * intros j J Live;rewrite(proj1(reflag_observed_slot schema m mf t j Obs))in Live|-*.
       rewrite(proj2(reflag_observed_slot schema m mf t j Obs));apply KeysPost,Keys;assumption.
     * intros i I;rewrite Hash;destruct(Reach i I)as[d[At Path]];exists d;split.
       -- rewrite(proj1(reflag_observed_slot schema m mf t _ Obs));exact At.
       -- intros e E;rewrite(proj1(reflag_observed_slot schema m mf t _ Obs));exact(Path e E).
Qed.

Theorem reflag_store_observed A D kind schema eq R hash KP m mf on newOn persistent scratch :
 StoreReflagObservation schema m mf ->
 negb(eqb(readWord mf(tier0 1)(W 1))(W 0))=newOn ->
 (forall t i a,R m t i a -> R mf t i a) ->
 (forall t i,hash mf t i=hash m t i) ->
 (forall t i key,KP m t i key -> KP mf t i key) ->
 StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
 StoreRelation A D kind schema eq R hash KP mf newOn persistent scratch.
Proof.
 intros Obs Flag Records Hash Keys [[Room Base][OldFlag[Persistent[Scratch[Low High]]]]].
 unfold StoreRelation;split.
 - rewrite(reflag_observed_control_size _ _ _ Obs),(reflag_observed_generation _ _ _ Obs).
   exact(conj Room Base).
 - split;[exact Flag|split].
   + exact(reflag_observed_tier A D kind schema eq R hash KP m mf(W 0)persistent
       Obs(or_introl eq_refl)(Records _)(Hash _)(Keys _)Persistent).
   + split.
     * exact(reflag_observed_tier A D kind schema eq R hash KP m mf(W 1)scratch
         Obs(or_intror eq_refl)(Records _)(Hash _)(Keys _)Scratch).
     * split;[exact(reflag_observed_layout schema m mf(W 0)Obs Low)|
              exact(reflag_observed_layout schema m mf(W 1)Obs High)].
Qed.

(** Concrete CTL[1] write. Only the generic record/hash/key frame obligations
    remain for the constructor-specific caller to discharge; a final store
    relation, successful endpoint, or flag-store bound is not a premise. *)
Theorem exact_reflag_store A D kind schema eq R hash KP m on persistent scratch w :
 SchemaWF schema ->
 (forall t i a,R m t i a -> R(reflagMemory m w)t i a) ->
 (forall t i,hash(reflagMemory m w)t i=hash m t i) ->
 (forall t i key,KP m t i key -> KP(reflagMemory m w)t i key) ->
 StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
 StoreRelation A D kind schema eq R hash KP(reflagMemory m w)
   (negb(eqb w(W 0)))persistent scratch.
Proof.
 intros WF Records Hash Keys Store.
 apply(reflag_store_observed A D kind schema eq R hash KP m(reflagMemory m w)
   on(negb(eqb w(W 0)))persistent scratch).
 - apply exact_reflag_observation;exact WF.
 - rewrite(reflag_flag_read m w(reflag_store_bound A D kind schema eq R hash KP m on persistent scratch WF Store));reflexivity.
 - exact Records.
 - exact Hash.
 - exact Keys.
 - exact Store.
Qed.

End AguaLArenaStoreReflag.
Print Assumptions AguaLArenaStoreReflag.reflag_store_bound.
Print Assumptions AguaLArenaStoreReflag.exact_reflag_store.
