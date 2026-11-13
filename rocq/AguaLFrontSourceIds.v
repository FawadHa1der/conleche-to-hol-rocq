(** Exact connection to the frontend's natural-ID table_get and cons update.
    This specializes the physical handle map; semantic handle decoding is a
    separate relation, established by arena constructor proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontNatIds AguaLFrontNatCalls AguaLFrontIdFresh AguaLFrontNatFresh.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontNatIds AguaLFrontNatCalls AguaLFrontIdFresh AguaLFrontNatFresh.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceIds.
Definition FrontSourceTable array counter schema m (table:list (nat*word)) :=
  FrontNatTable array counter schema m (table_get table).
Theorem source_table_bind table i value j :
  table_get ((i,value)::table) j=bindNatId (table_get table) i value j.
Proof. cbn [table_get];unfold bindNatId;rewrite Nat.eqb_sym;reflexivity. Qed.
Theorem front_source_get p fuel name array counter schema findName state i values final table :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) -> FrontSourceTable array counter schema (heap state) table ->
  invoke p (exec p fuel) name [i] state=Ok(values,final) ->
  final=state /\ exists value,table_get table (wordId i)=Some value /\ values=[value] /\ U value<4294967296.
Proof. apply front_nat_get. Qed.
Theorem front_source_put p fuel name array counter schema findName putName grow state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontSourceTable array counter schema (heap state) table -> U value<4294967296 ->
  (FrontSparsePath (heap state) array counter i -> table_get table (wordId i)=None -> memoGrowNeeded schema (heap state)=false) ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontSourceTable array counter schema (heap final) ((wordId i,value)::table).
Proof.
  intros Lookup Find Put Ctl Array Memo Control Count Relation Fits NoGrow Run.
  destruct (front_nat_put p fuel name array counter schema findName putName grow state i value values final
    (table_get table) Lookup Find Put Ctl Array Memo Control Count Relation Fits NoGrow Run) as [Values [Locals Updated]].
  split;[exact Values|split;[exact Locals|]].
  eapply front_table_pointwise;[intro j;symmetry;apply source_table_bind|exact Updated].
Qed.
Print Assumptions front_source_get.
Print Assumptions front_source_put.
Theorem front_source_fresh p fuel name array counter schema findName state i values final table :
  lookup p name=Some (exactFrontIdFresh counter findName) -> lookup p findName=Some (exactMemoFind schema) ->
  FrontSourceTable array counter schema (heap state) table ->
  invoke p (exec p fuel) name [i] state=Ok(values,final) ->
  values=[W 0] /\ final=state /\ table_bound table (wordId i)=false.
Proof.
  intros Fresh Find Relation Run;destruct (front_nat_fresh p fuel name array counter schema findName state i values final
    (table_get table) Fresh Find Relation Run) as [Values [State Absent]].
  split;[exact Values|split;[exact State|unfold table_bound;rewrite Absent;reflexivity]].
Qed.
Print Assumptions front_source_fresh.
End AguaLFrontSourceIds.
