(** A defined physical dense/sparse getter value. Successful original getter
    calls determine this value, without a supplied ID-lookup oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseGet
 AguaLArenaMemoFindFunction AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseGet
 AguaLArenaMemoFindFunction AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdValue.
Definition frontIdValue array counter schema m i:=
 if U i<?U(readWord m(tier0 1)counter)then frontDenseRead m array i else
 match memoFindModel schema m i(W 0)with
 |[flag;slot;steps]=>if eqb flag(W 1)then memoValue schema m slot else W 0
 |_=>W 0 end.
Local Opaque U W.
Theorem front_id_value_invoke p fuel name array counter schema findName s i values final:
 lookup p name=Some(exactFrontIdGet array counter(memoArray schema)findName)->lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p fuel)name[i]s=Ok(values,final)->final=s /\values=[frontIdValue array counter schema(heap s)i].
Proof.
 intros Get Find Run;unfold frontIdValue;destruct(U i<?U(readWord(heap s)(tier0 1)counter))eqn:Inside.
 - apply Z.ltb_lt in Inside;destruct(front_id_get_dense_invoke p fuel name array counter(memoArray schema)findName s i values final Get Inside Run)as[Values Final];auto.
 - apply Z.ltb_ge in Inside;destruct(front_id_get_sparse_invoke p fuel name array counter schema findName s i values final Get Find Inside Run)
   as[Final[NotTomb[slot[steps[Model Values]]]]].
   rewrite Model,X64Words.eqb_refl;auto.
Qed.
End AguaLFrontIdValue.
Print Assumptions AguaLFrontIdValue.front_id_value_invoke.
