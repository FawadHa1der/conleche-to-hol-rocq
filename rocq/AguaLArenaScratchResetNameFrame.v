(** Concrete name record/pool observations across the exact reset memory.
    Persistent control words are derived from the literal write set; an
    arbitrary ScratchFrame alone would not preserve CTL observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaNamePhysical
  AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetEpoch AguaLArenaScratchResetSlotLaws.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaNamePhysical
  AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetEpoch AguaLArenaScratchResetSlotLaws.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetNameFrame.
Lemma name_records_outside_reset c : ResetNameConstructor c ->
  recordArray(constructorSchema c)<>1%nat /\
  recordArray(constructorSchema c)<>62%nat /\
  ~In(recordArray(constructorSchema c))scratchSlots.
Proof.
  intros [ -> | [ -> | -> ] ]; unfold scratchSlots; cbn [constructorSchema recordArray In];
    intuition discriminate.
Qed.
Theorem scratch_reset_name_record_array m f c tier : ResetNameConstructor c ->
  words(scratchResetMemory m f)(tierA(recordArray(constructorSchema c))tier)=
  words m(tierA(recordArray(constructorSchema c))tier).
Proof.
  intro Selected;destruct(name_records_outside_reset c Selected)as[Ctl[Pt Slots]].
  apply(proj2(proj2(proj2(scratch_reset_frame m f)))).
  - intro Eq;apply(f_equal arr)in Eq;exact(Ctl Eq).
  - intro Eq;apply(f_equal arr)in Eq;exact(Pt Eq).
  - intros sa Member Eq;apply(f_equal arr)in Eq;cbn[tierA arr]in Eq.
    apply Slots;now rewrite Eq.
Qed.
Theorem scratch_reset_name_field m f c tier index fieldIndex : ResetNameConstructor c ->
  field(constructorSchema c)(scratchResetMemory m f)tier index fieldIndex=
  field(constructorSchema c)m tier index fieldIndex.
Proof.
  intro Selected;unfold field,readWord;rewrite scratch_reset_name_record_array by exact Selected;reflexivity.
Qed.
Theorem scratch_reset_pool_array m f tier :
  words(scratchResetMemory m f)(tierA 0 tier)=words m(tierA 0 tier).
Proof.
  apply(proj2(proj2(proj2(scratch_reset_frame m f)))).
  - intro Eq;apply(f_equal arr)in Eq;discriminate.
  - intro Eq;apply(f_equal arr)in Eq;discriminate.
  - intros sa Member Eq;apply(f_equal arr)in Eq;cbn[tierA arr]in Eq.
    subst sa;unfold scratchSlots in Member;cbn in Member;intuition discriminate.
Qed.
Theorem scratch_reset_pool_read m f address :
  poolRead(scratchResetMemory m f)address=poolRead m address.
Proof. unfold poolRead,readWord;rewrite scratch_reset_pool_array;reflexivity. Qed.
Theorem scratch_reset_name_bytes m f offset length :
  namePoolBytes(scratchResetMemory m f)offset length=namePoolBytes m offset length.
Proof.
  unfold namePoolBytes;apply map_ext;intro index;rewrite scratch_reset_pool_read;reflexivity.
Qed.
Theorem scratch_reset_persistent_name_slots m f c : ResetNameConstructor c ->
  words(scratchResetMemory m f)(tier0(slotArray(constructorSchema c)))=
  words m(tier0(slotArray(constructorSchema c))).
Proof.
  intro Selected;apply(proj2(proj2(proj2(scratch_reset_frame m f)))).
  - destruct Selected as [ -> | [ -> | -> ] ];discriminate.
  - destruct Selected as [ -> | [ -> | -> ] ];discriminate.
  - intros sa Member;change(Tiered(slotArray(constructorSchema c))false<>Tiered sa true);discriminate.
Qed.
Lemma scratch_reset_other_control m f index :
  W 0<>index -> W 1<>index -> W 62<>index ->
  Forall(fun k=>W k<>index)scratchCounts ->
  readWord(scratchResetMemory m f)(tier0 1)index=readWord m(tier0 1)index.
Proof.
  intros Top Flag Epoch Counts.
  unfold scratchResetMemory,scratchTailMemory,scratchTopMemory.
  rewrite read_word_set64_index by exact Top.
  unfold scratchSavedMemory;destruct(eqb _ _).
  all:try rewrite read_word_set64_other by discriminate.
  all:unfold scratchMemoryA;rewrite scratch_zero_ctl_read by exact Counts.
  all:rewrite read_word_set64_index by exact Flag.
  all:rewrite read_word_set64_index by exact Epoch.
  all:unfold scratchPreMemory;destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62)));
    [|reflexivity].
  all:rewrite read_word_set64_index by exact Epoch.
  all:unfold readWord;rewrite scratch_vac_ctl;reflexivity.
Qed.
Lemma scratch_counts_apart index :
  forallb (fun k => negb (eqb (W k) index)) scratchCounts = true ->
  Forall (fun k => W k <> index) scratchCounts.
Proof.
  intros Tests. apply Forall_forall. intros k Member Same.
  apply forallb_forall with (x:=k) in Tests; [|exact Member].
  rewrite Same, eqb_refl in Tests. discriminate.
Qed.
Theorem scratch_reset_persistent_name_count m f c : ResetNameConstructor c ->
  count(constructorSchema c)(scratchResetMemory m f)(W 0)=count(constructorSchema c)m(W 0).
Proof.
  intro Selected;unfold count;rewrite add_zero.
  destruct Selected as [ -> | [ -> | -> ] ].
  all: cbn [constructorSchema countAddress]; apply scratch_reset_other_control;
    [discriminate|discriminate|discriminate|apply scratch_counts_apart; vm_compute; reflexivity].
Qed.
Theorem scratch_reset_string_record m f tier index key :
  NameStringRecord(scratchResetMemory m f)tier index key <-> NameStringRecord m tier index key.
Proof.
  unfold NameStringRecord;rewrite !scratch_reset_name_field by (right;left;reflexivity).
  rewrite scratch_reset_name_bytes;reflexivity.
Qed.
Theorem scratch_reset_number_record m f tier index key :
  NameNumberRecord(scratchResetMemory m f)tier index key <-> NameNumberRecord m tier index key.
Proof.
  unfold NameNumberRecord;rewrite !scratch_reset_name_field by (right;right;reflexivity);reflexivity.
Qed.
Theorem scratch_reset_string_hash m f tier index :
  nameStringStoredHash(scratchResetMemory m f)tier index=nameStringStoredHash m tier index.
Proof.
  unfold nameStringStoredHash;apply scratch_reset_name_field;right;left;reflexivity.
Qed.
Theorem scratch_reset_number_hash m f tier index :
  nameNumberHash(scratchResetMemory m f)tier index=nameNumberHash m tier index.
Proof.
  unfold nameNumberHash;rewrite !scratch_reset_name_field by (right;right;reflexivity);reflexivity.
Qed.
Theorem scratch_reset_persistent_name_observed rows m f :
  NameTierObserved rows m(W 0) -> NameTierObserved rows(scratchResetMemory m f)(W 0).
Proof.
  intro Observed;constructor.
  - rewrite scratch_reset_persistent_name_count by (left;reflexivity).
    exact(anon_count rows m(W 0)Observed).
  - rewrite scratch_reset_persistent_name_count by (right;left;reflexivity).
    exact(str_count rows m(W 0)Observed).
  - rewrite scratch_reset_persistent_name_count by (right;right;reflexivity).
    exact(num_count rows m(W 0)Observed).
  - intros index key Row;apply(proj2(scratch_reset_string_record m f(W 0)index key)).
    exact(str_record rows m(W 0)Observed index key Row).
  - intros index key Row;apply(proj2(scratch_reset_number_record m f(W 0)index key)).
    exact(num_record rows m(W 0)Observed index key Row).
Qed.
Theorem scratch_reset_persistent_physical_node m f tag index :
  physicalNameNode(scratchResetMemory m f)(W 0)tag index=physicalNameNode m(W 0)tag index.
Proof.
  unfold physicalNameNode.
  rewrite !scratch_reset_persistent_name_count by (unfold ResetNameConstructor;auto).
  rewrite !scratch_reset_name_field by (unfold ResetNameConstructor;auto).
  rewrite scratch_reset_name_bytes;reflexivity.
Qed.
End AguaLArenaScratchResetNameFrame.
Print Assumptions AguaLArenaScratchResetNameFrame.scratch_reset_persistent_name_count.
Print Assumptions AguaLArenaScratchResetNameFrame.scratch_reset_name_bytes.
