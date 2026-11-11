(** Complete pair-table append. The generic accessor interface is instantiated
    below by the concrete packed and separate representations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaExactProbe
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendStore AguaLArenaKeyedProbe AguaLArenaPackKey
  AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPairAppendContracts AguaLArenaPairAppendQuery.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaExactProbe
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendStore AguaLArenaKeyedProbe AguaLArenaPackKey
  AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPairAppendContracts AguaLArenaPairAppendQuery.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairAppendStore.
Local Opaque U W packKey.
Theorem pair_append_persistent D kind schema lo hi hashKey m persistent scratch a b vs j d dd :
  SchemaWF schema -> U a<4294967296 -> U b<4294967296 -> PairAccessFrame schema lo hi ->
  PairStore D kind schema lo hi hashKey m false persistent scratch ->
  NewRecord (word*word) schema (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
    (fun m t i=>hashKey (lo m t i) (hi m t i))
    (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
    m vs (a,b) (hashKey a b) (packKey a b) ->
  keyedProbe (slotArray schema) m (W 0) (hashKey a b) (packKey a b)=[W 0;W 0;j;d] ->
  PushRoom schema m (W 0) -> Z.of_nat (List.length vs)=U (recordWidth schema) ->
  PairStore D kind schema lo hi hashKey (appendRecord schema m (W 0) vs j (count schema m (W 0)) (packKey a b)) false
    (push pairEq persistent (a,b) dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch.
Proof.
  intros WF A B Access Rel New Probe Room Length.
  apply append_store_persistent with (mt:=pairMatch lo hi m (W 0) a b) (ex:=true) (qhash:=hashKey a b) (d:=d);
    [exact WF|exact pair_eq_law|exact Rel|exact (pair_record_frame schema lo hi hashKey Access)|
     exact (pair_key_frame schema lo hi hashKey Access)|exact New|
     exact (pair_record_match lo hi m (W 0) a b)|exact (pair_query_key lo hi m (W 0) a b A B)|
     exact (pair_match_hash lo hi hashKey m (W 0) a b)| |exact Room|exact Length].
  unfold storeProbe; rewrite exact_probe with (mt':=fun _=>true); exact Probe.
Qed.
Theorem pair_append_scratch D kind schema lo hi hashKey m on persistent scratch a b vs j d dd :
  SchemaWF schema -> U a<4294967296 -> U b<4294967296 -> PairAccessFrame schema lo hi ->
  PairStore D kind schema lo hi hashKey m on persistent scratch ->
  NewRecord (word*word) schema (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
    (fun m t i=>hashKey (lo m t i) (hi m t i))
    (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
    m vs (a,b) (hashKey a b) (packKey a b) ->
  keyedProbe (slotArray schema) m (W 1) (hashKey a b) (packKey a b)=[W 0;W 0;j;d] ->
  PushRoom schema m (W 1) -> Z.of_nat (List.length vs)=U (recordWidth schema) ->
  PairStore D kind schema lo hi hashKey (appendRecord schema m (W 1) vs j (count schema m (W 1)) (packKey a b)) on
    persistent (push pairEq scratch (a,b) dd (decode (makeHandle schema (W 1) (count schema m (W 1))))).
Proof.
  intros WF A B Access Rel New Probe Room Length.
  apply append_store_scratch with (mt:=pairMatch lo hi m (W 1) a b) (ex:=true) (qhash:=hashKey a b) (d:=d);
    [exact WF|exact pair_eq_law|exact Rel|exact (pair_record_frame schema lo hi hashKey Access)|
     exact (pair_key_frame schema lo hi hashKey Access)|exact New|
     exact (pair_record_match lo hi m (W 1) a b)|exact (pair_query_key lo hi m (W 1) a b A B)|
     exact (pair_match_hash lo hi hashKey m (W 1) a b)| |exact Room|exact Length].
  unfold storeProbe; rewrite exact_probe with (mt':=fun _=>true); exact Probe.
Qed.
Print Assumptions pair_append_persistent.
Print Assumptions pair_append_scratch.
End AguaLArenaPairAppendStore.
