(** Complete logical two-tier one-word store after concrete append writes,
    from the actual exact probe miss. Growth remains a separate following phase. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaExactProbe
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendStore AguaLArenaKeyedProbe AguaLArenaWordAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaExactProbe
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendStore AguaLArenaKeyedProbe AguaLArenaWordAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordAppendStore.
Local Opaque U W.
Theorem word_append_persistent D kind schema hashKey m persistent scratch key j d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema hashKey m false persistent scratch ->
  keyedProbe (slotArray schema) m (W 0) (hashKey key) key=[W 0;W 0;j;d] -> PushRoom schema m (W 0) ->
  WordStore D kind schema hashKey (appendRecord schema m (W 0) [key] j (count schema m (W 0)) key) false
    (push eqb persistent key dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch.
Proof.
  intros WF Width Rel Probe Room; apply append_store_persistent with
    (mt:=fun i=>eqb (field schema m (W 0) i (W 0)) key) (ex:=true) (qhash:=hashKey key) (d:=d);
    [exact WF|apply word_eq_law|exact Rel|apply word_record_frame; exact Width|apply word_key_frame; exact Width|
     apply word_new_record; assumption| | | | |exact Room|rewrite Width,one_unsigned; reflexivity].
  - intros i a Record; rewrite Record; apply eqb_spec.
  - intros i K Record; split; [intro Same; apply eqb_spec in Same; congruence|intros Exact Same; apply eqb_spec; congruence].
  - intros i Same; apply eqb_spec in Same; rewrite Same; reflexivity.
  - change (keyedProbe (slotArray schema) m (W 0) (hashKey key) key=[W 0;W 0;j;d]) in Probe.
    unfold storeProbe; rewrite exact_probe with (mt':=fun _=>true); exact Probe.
Qed.
Theorem word_append_scratch D kind schema hashKey m on persistent scratch key j d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema hashKey m on persistent scratch ->
  keyedProbe (slotArray schema) m (W 1) (hashKey key) key=[W 0;W 0;j;d] -> PushRoom schema m (W 1) ->
  WordStore D kind schema hashKey (appendRecord schema m (W 1) [key] j (count schema m (W 1)) key) on
    persistent (push eqb scratch key dd (decode (makeHandle schema (W 1) (count schema m (W 1))))).
Proof.
  intros WF Width Rel Probe Room; apply append_store_scratch with
    (mt:=fun i=>eqb (field schema m (W 1) i (W 0)) key) (ex:=true) (qhash:=hashKey key) (d:=d);
    [exact WF|apply word_eq_law|exact Rel|apply word_record_frame; exact Width|apply word_key_frame; exact Width|
     apply word_new_record; assumption| | | | |exact Room|rewrite Width,one_unsigned; reflexivity].
  - intros i a Record; rewrite Record; apply eqb_spec.
  - intros i K Record; split; [intro Same; apply eqb_spec in Same; congruence|intros Exact Same; apply eqb_spec; congruence].
  - intros i Same; apply eqb_spec in Same; rewrite Same; reflexivity.
  - change (keyedProbe (slotArray schema) m (W 1) (hashKey key) key=[W 0;W 0;j;d]) in Probe.
    unfold storeProbe; rewrite exact_probe with (mt':=fun _=>true); exact Probe.
Qed.
Print Assumptions word_append_persistent.
Print Assumptions word_append_scratch.
End AguaLArenaWordAppendStore.
