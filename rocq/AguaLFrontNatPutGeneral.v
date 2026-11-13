(** The actual frontend natural-ID setter, including successful rehash growth.
    No restriction on the source growth test remains. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut
  AguaLFrontNatIds AguaLFrontNatCalls AguaLFrontTablePutGeneral.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut
  AguaLFrontNatIds AguaLFrontNatCalls AguaLFrontTablePutGeneral.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatPutGeneral.
Theorem front_nat_put_general p fuel name array counter schema findName putName state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontNatTable array counter schema (heap state) table -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontNatTable array counter schema (heap final) (bindNatId table (wordId i) value).
Proof.
  intros Lookup Find Put Ctl Array Memo Control Count Relation Fits Run.
  destruct (front_table_put_general p fuel name array counter schema findName putName state i value values final
    (fun k=>table (wordId k)) Lookup Find Put Ctl Array Memo Control Count Relation Fits Run)
    as [Values [Locals Updated]].
  split;[exact Values|split;[exact Locals|apply front_nat_binding;exact Updated]].
Qed.
Print Assumptions front_nat_put_general.
End AguaLFrontNatPutGeneral.
