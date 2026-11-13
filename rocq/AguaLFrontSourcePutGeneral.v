(** Successful actual table insertion implements the exact frontend cons update,
    including the path that doubles and rehashes its sparse table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut
  AguaLFrontNatIds AguaLFrontNatPutGeneral AguaLFrontSourceIds.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut
  AguaLFrontNatIds AguaLFrontNatPutGeneral AguaLFrontSourceIds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePutGeneral.
Theorem front_source_put_general p fuel name array counter schema findName putName state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontSourceTable array counter schema (heap state) table -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontSourceTable array counter schema (heap final) ((wordId i,value)::table).
Proof.
  intros Lookup Find Put Ctl Array Memo Control Count Relation Fits Run.
  destruct (front_nat_put_general p fuel name array counter schema findName putName state i value values final
    (table_get table) Lookup Find Put Ctl Array Memo Control Count Relation Fits Run) as [Values [Locals Updated]].
  split;[exact Values|split;[exact Locals|]].
  eapply front_table_pointwise;[intro j;symmetry;apply source_table_bind|exact Updated].
Qed.
Theorem front_source_get_after_put p putFuel getFuel putFunction getFunction array counter schema findName putName
    state i value putValues middle getValues final table :
  lookup p putFunction=Some (exactFrontIdPut array counter findName putName) ->
  lookup p getFunction=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontSourceTable array counter schema (heap state) table -> U value<4294967296 ->
  invoke p (exec p putFuel) putFunction [i;value] state=Ok(putValues,middle) ->
  invoke p (exec p getFuel) getFunction [i] middle=Ok(getValues,final) ->
  putValues=[W 0] /\ getValues=[value] /\ final=middle /\ locals final=locals state /\
  FrontSourceTable array counter schema (heap final) ((wordId i,value)::table).
Proof.
  intros PutFunction GetFunction Find Put Ctl Array Memo Control Count Relation Fits PutRun GetRun.
  destruct (front_source_put_general p putFuel putFunction array counter schema findName putName state i value
    putValues middle table PutFunction Find Put Ctl Array Memo Control Count Relation Fits PutRun)
    as [PutValues [Locals Updated]].
  destruct (front_source_get p getFuel getFunction array counter schema findName middle i getValues final
    ((wordId i,value)::table) GetFunction Find Updated GetRun) as [Final [found [Found [Values Bound]]]].
  cbn [table_get] in Found;rewrite Nat.eqb_refl in Found;inversion Found;subst found.
  subst final;split;[exact PutValues|split;[exact Values|split;[reflexivity|split;[exact Locals|exact Updated]]]].
Qed.
Theorem front_source_get_other_after_put p putFuel getFuel putFunction getFunction array counter schema findName putName
    state i j value putValues middle getValues final table :
  lookup p putFunction=Some (exactFrontIdPut array counter findName putName) ->
  lookup p getFunction=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontSourceTable array counter schema (heap state) table -> U value<4294967296 -> i<>j ->
  invoke p (exec p putFuel) putFunction [i;value] state=Ok(putValues,middle) ->
  invoke p (exec p getFuel) getFunction [j] middle=Ok(getValues,final) ->
  putValues=[W 0] /\ final=middle /\ locals final=locals state /\
  exists found,table_get table (wordId j)=Some found /\ getValues=[found] /\ U found<4294967296.
Proof.
  intros PutFunction GetFunction Find Put Ctl Array Memo Control Count Relation Fits Different PutRun GetRun.
  destruct (front_source_put_general p putFuel putFunction array counter schema findName putName state i value
    putValues middle table PutFunction Find Put Ctl Array Memo Control Count Relation Fits PutRun)
    as [PutValues [Locals Updated]].
  destruct (front_source_get p getFuel getFunction array counter schema findName middle j getValues final
    ((wordId i,value)::table) GetFunction Find Updated GetRun) as [Final [found [Found [Values Bound]]]].
  assert (Indices:Nat.eqb (wordId i) (wordId j)=false).
  { apply Nat.eqb_neq;intro Same;apply Different;apply word_id_injective;exact Same. }
  cbn [table_get] in Found;rewrite Indices in Found.
  subst final;split;[exact PutValues|split;[reflexivity|split;[exact Locals|]]].
  exists found;repeat split;assumption.
Qed.
Print Assumptions front_source_put_general.
Print Assumptions front_source_get_after_put.
Print Assumptions front_source_get_other_after_put.
End AguaLFrontSourcePutGeneral.
