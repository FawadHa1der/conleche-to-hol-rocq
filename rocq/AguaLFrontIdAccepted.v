(** Every accepted real dense/sparse getter rejects the NONE sentinel,
    returns exactly one physical handle, and preserves the complete state. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseGet.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdAccepted.
Theorem front_id_get_accepted p fuel name array counter schema findName s i values final:
 lookup p name=Some(exactFrontIdGet array counter(memoArray schema)findName)->
 lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p fuel)name[i]s=Ok(values,final)->
 final=s /\ i<>W 18446744073709551615 /\ exists value,values=[value].
Proof.
 intros Lookup Find Run.
 destruct(Z_lt_ge_dec(U i)(U(readWord(heap s)(tier0 1)counter)))as[Inside|Outside].
 - destruct(front_id_get_dense_invoke p fuel name array counter(memoArray schema)findName s i values final Lookup Inside Run)
   as[Values State];split;[exact State|];split.
   + intro Bad;rewrite Bad in Inside;change(18446744073709551615<U(readWord(heap s)(tier0 1)counter))in Inside.
     pose proof(U_range(readWord(heap s)(tier0 1)counter));unfold wordModulus in *;lia.
   + exists(frontDenseRead(heap s)array i);exact Values.
 - apply Z.ge_le in Outside.
   destruct(front_id_get_sparse_invoke p fuel name array counter schema findName s i values final Lookup Find Outside Run)
   as[State[Allowed[slot[steps[Miss Values]]]]].
   split;[exact State|];split;[exact Allowed|];eexists;exact Values.
Qed.
End AguaLFrontIdAccepted.
Print Assumptions AguaLFrontIdAccepted.front_id_get_accepted.
