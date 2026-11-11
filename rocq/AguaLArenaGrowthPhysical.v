(** Slot growth preserves control, every record word and the complete other
    tier; these facts discharge the existing record/key frame contracts. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaSchemaArrays AguaLArenaAppendContracts AguaLArenaGrowthFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaSchemaArrays AguaLArenaAppendContracts AguaLArenaGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthPhysical.
Local Opaque U W add mul sub.
Theorem growth_read_other a m mf b q : GrowthFrame a m mf -> b<>a -> readWord mf b q=readWord m b q.
Proof. intros Frame Other; unfold readWord; rewrite (growth_words _ _ _ Frame b Other); reflexivity. Qed.
Theorem growth_control schema m mf tier q : SchemaWF schema -> GrowthFrame (tierA (slotArray schema) tier) m mf ->
  readWord mf (tier0 1) q=readWord m (tier0 1) q.
Proof. intros WF Frame; apply growth_read_other with (tierA (slotArray schema) tier); [exact Frame|];
  pose proof (schema_slots_control schema tier WF); congruence. Qed.
Theorem growth_fields schema m mf tier t i f : SchemaWF schema -> GrowthFrame (tierA (slotArray schema) tier) m mf ->
  field schema mf t i f=field schema m t i f.
Proof. intros WF Frame; unfold field; apply growth_read_other with (tierA (slotArray schema) tier);
  [exact Frame|apply schema_records_slots; exact WF]. Qed.
Theorem growth_outside schema m mf tier : SchemaWF schema -> U tier<2 ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> OutsideEqual schema m mf.
Proof.
  intros WF Tier Frame; split.
  - intros b R0 R1 S0 S1 C; apply (growth_words _ _ _ Frame); destruct (tier_small_cases tier Tier) as [-> | ->]; assumption.
  - apply growth_control with (schema:=schema) (tier:=tier); assumption.
Qed.
Theorem growth_interpretations A schema R hash KP m mf tier : SchemaWF schema -> U tier<2 ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  forall t i,(forall a,R m t i a -> R mf t i a) /\ hash mf t i=hash m t i /\
    (forall key,KP m t i key -> KP mf t i key).
Proof.
  intros WF Tier Frame RF KF t i.
  assert (Fields:forall f,U f<U (recordWidth schema) -> field schema mf t i f=field schema m t i f).
  { intros f F; apply growth_fields with tier; assumption. }
  destruct (RF m mf t i (growth_outside schema m mf tier WF Tier Frame) Fields) as [Rec Hash].
  split; [exact Rec|]; split; [exact Hash|apply KF; assumption].
Qed.
Theorem growth_other_metadata schema m mf tier t : SchemaWF schema -> U tier<2 -> U t<2 -> t<>tier ->
  GrowthFrame (tierA (slotArray schema) tier) m mf ->
  slotCount (slotArray schema) mf t=slotCount (slotArray schema) m t /\
  slotOffset (slotArray schema) mf t=slotOffset (slotArray schema) m t /\
  (forall j,slotValue schema mf t j=slotValue schema m t j /\ slotKey schema mf t j=slotKey schema m t j).
Proof.
  intros WF Tier T Different Frame.
  assert (Other:tierA (slotArray schema) t<>tierA (slotArray schema) tier).
  { intro Same; apply Different; apply tier_array_injective with (slotArray schema); assumption. }
  assert (Read:forall q,readWord mf (tierA (slotArray schema) t) q=readWord m (tierA (slotArray schema) t) q).
  { intro q; apply growth_read_other with (tierA (slotArray schema) tier); assumption. }
  assert (N:slotCount (slotArray schema) mf t=slotCount (slotArray schema) m t) by (unfold slotCount; rewrite Read; reflexivity).
  assert (O:slotOffset (slotArray schema) mf t=slotOffset (slotArray schema) m t) by (unfold slotOffset; apply Read).
  split; [exact N|]; split; [exact O|]; intro j.
  unfold slotValue,slotKey,slotAddress,slotStart,slotBase; rewrite O,!Read,(growth_control schema m mf tier _ WF Frame); split; reflexivity.
Qed.
Theorem growth_other_layout schema m mf tier t : SchemaWF schema -> U tier<2 -> U t<2 -> t<>tier ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> TierLayout schema m t -> TierLayout schema mf t.
Proof.
  intros WF Tier T Different Frame Layout; destruct (growth_other_metadata schema m mf tier t WF Tier T Different Frame) as [N [O Reads]].
  unfold TierLayout; rewrite (growth_sizes _ _ _ Frame),N,O; exact Layout.
Qed.
Print Assumptions growth_interpretations.
End AguaLArenaGrowthPhysical.
