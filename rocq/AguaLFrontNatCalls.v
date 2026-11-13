(** Actual parser table calls refine natural-ID map reads and insertion.
    Natural IDs are converted only under the proved word-range guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTablePut AguaLFrontNatIds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTablePut AguaLFrontNatIds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatCalls.
Theorem front_nat_get p fuel name array counter schema findName s i values final table :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) -> FrontNatTable array counter schema (heap s) table ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) ->
  final=s /\ exists value,table (wordId i)=Some value /\ values=[value] /\ U value<4294967296.
Proof. intros Get Find Relation Run;exact (front_table_get p fuel name array counter schema findName s i values final
  (fun k=>table (wordId k)) Get Find Relation Run). Qed.
Theorem front_nat_get_index p fuel name array counter schema findName s index values final table :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) -> FrontNatTable array counter schema (heap s) table ->
  Z.of_nat index<wordModulus -> invoke p (exec p fuel) name [W (Z.of_nat index)] s=Ok(values,final) ->
  final=s /\ exists value,table index=Some value /\ values=[value] /\ U value<4294967296.
Proof.
  intros Get Find Relation Range Run;pose proof (front_nat_get p fuel name array counter schema findName s
    (W (Z.of_nat index)) values final table Get Find Relation Run) as Result.
  rewrite word_id_of_nat in Result by exact Range;exact Result.
Qed.
Theorem front_nat_put p fuel name array counter schema findName putName grow state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontNatTable array counter schema (heap state) table -> U value<4294967296 ->
  (FrontSparsePath (heap state) array counter i -> table (wordId i)=None -> memoGrowNeeded schema (heap state)=false) ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontNatTable array counter schema (heap final) (bindNatId table (wordId i) value).
Proof.
  intros Lookup Find Put Ctl Array Memo Control Count Relation Fits NoGrow Run.
  destruct (front_table_put_call p fuel name array counter schema findName putName grow state i value values final
    (fun k=>table (wordId k)) Lookup Find Put Ctl Array Memo Control Count Relation Fits NoGrow Run)
    as [Values [Locals Updated]].
  split;[exact Values|split;[exact Locals|apply front_nat_binding;exact Updated]].
Qed.
Theorem front_nat_zero array counter schema m :
  Z.of_nat (List.length (words m (tier0 array)))<2^63 ->
  U counter<Z.of_nat (List.length (words m (tier0 1))) ->
  U (memoControl schema)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  (forall i,readWord m (tier0 1) i=W 0) -> (forall i,readWord m (tier0 (memoArray schema)) i=W 0) ->
  FrontNatTable array counter schema m (fun _=>None).
Proof. apply front_table_zero. Qed.
Print Assumptions front_nat_get_index.
Print Assumptions front_nat_put.
End AguaLFrontNatCalls.
