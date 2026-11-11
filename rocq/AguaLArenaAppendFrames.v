(** Discharging the physical outside/record frames of the generic append contracts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads AguaLArenaAppendFields AguaLArenaAppendContracts.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads AguaLArenaAppendFields AguaLArenaAppendContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendFrames.
Local Opaque U W add mul.
Theorem count_address_value s t : SchemaWF s -> U t<2 ->
  U (add (countAddress s) t)=U (countAddress s)+U t.
Proof.
  intros WF T; pose proof (count_bounds s WF); pose proof (U_range t).
  rewrite add_unsigned,Z.mod_small; [reflexivity|unfold wordModulus; lia].
Qed.
Theorem count_address_bound s m t : SchemaWF s -> U t<2 ->
  U (countAddress s)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  bound (add (countAddress s) t) (words m (tier0 1))=true.
Proof. intros WF T Room; unfold bound; apply Z.ltb_lt; rewrite count_address_value by assumption; lia. Qed.
Theorem append_outside s m t vs j c q : SchemaWF s -> U t<2 ->
  OutsideEqual s m (appendRecord s m t vs j c q).
Proof.
  intros WF T; split.
  - intros b R0 R1 S0 S1 C; apply append_array_frame; try assumption;
      destruct (tier_small_cases t T) as [-> | ->]; assumption.
  - rewrite append_control by assumption.
    assert (Nonzero:add (countAddress s) t<>W 0).
    { intro Same; apply (f_equal U) in Same; rewrite count_address_value,zero_unsigned in Same by assumption.
      pose proof (count_bounds s WF); pose proof (U_range t); lia. }
    rewrite (proj2 (eqb_false _ _) Nonzero); reflexivity.
Qed.
Theorem append_old_record_frame A s R hash KP m t vs j c q :
  SchemaWF s -> U t<2 -> U c<nodeCapacity s -> Z.of_nat (List.length vs)=U (recordWidth s) ->
  RecordFrame A s R hash -> KeyFrame s hash KP ->
  forall i,U i<U c ->
    (forall a,R m t i a -> R (appendRecord s m t vs j c q) t i a) /\
    hash (appendRecord s m t vs j c q) t i=hash m t i /\
    (forall key,KP m t i key -> KP (appendRecord s m t vs j c q) t i key).
Proof.
  intros WF T Cap Length RF KF i I.
  assert (C:U c<1073741824) by (unfold nodeCapacity in Cap; destruct (wideRecords s); lia).
  assert (Fields:forall f,U f<U (recordWidth s) -> field s (appendRecord s m t vs j c q) t i f=field s m t i f).
  { intros f F; apply append_field_old; try assumption; try lia; right; intro Same; subst i; lia. }
  destruct (RF m (appendRecord s m t vs j c q) t i (append_outside s m t vs j c q WF T) Fields) as [Records Hash].
  split; [exact Records|split; [exact Hash|]].
  apply KF; assumption.
Qed.
Print Assumptions append_old_record_frame.
End AguaLArenaAppendFrames.
