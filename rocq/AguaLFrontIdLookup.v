(** Partial physical lookup retains sparse misses. Under the complete source
    table representation, every returned value is the source table value. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseGet
 AguaLArenaMemoFindFunction AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode
 AguaLFrontIdValue AguaLFrontTableRelation AguaLFrontIdSparseRelation AguaLArenaMemoLogicalHit.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseGet
 AguaLArenaMemoFindFunction AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode
 AguaLFrontIdValue AguaLFrontTableRelation AguaLFrontIdSparseRelation AguaLArenaMemoLogicalHit.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdLookup.
Definition frontIdLookup array counter schema m i:=
 if U i<?U(readWord m(tier0 1)counter)then Some(frontDenseRead m array i)else
 match memoFindModel schema m i(W 0)with
 |[flag;slot;steps]=>if eqb flag(W 1)then Some(memoValue schema m slot)else None
 |_=>None end.
Local Opaque U W.
Theorem front_id_lookup_invoke p fuel name array counter schema findName s i values final:
 lookup p name=Some(exactFrontIdGet array counter(memoArray schema)findName)->lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p fuel)name[i]s=Ok(values,final)->
 final=s /\exists value,values=[value] /\frontIdLookup array counter schema(heap s)i=Some value.
Proof.
 intros Get Find Run;unfold frontIdLookup;destruct(U i<?U(readWord(heap s)(tier0 1)counter))eqn:Inside.
 - apply Z.ltb_lt in Inside;destruct(front_id_get_dense_invoke p fuel name array counter(memoArray schema)findName s i values final Get Inside Run)as[Values Final].
   split;[exact Final|eexists;split;[exact Values|reflexivity]].
 - apply Z.ltb_ge in Inside;destruct(front_id_get_sparse_invoke p fuel name array counter schema findName s i values final Get Find Inside Run)
   as[Final[NotTomb[slot[steps[Model Values]]]]].
   rewrite Model,X64Words.eqb_refl;split;[exact Final|eexists;split;[exact Values|reflexivity]].
Qed.
Theorem front_id_lookup_value array counter schema m i value:
 frontIdLookup array counter schema m i=Some value->frontIdValue array counter schema m i=value.
Proof.
 unfold frontIdLookup,frontIdValue;destruct(U i<?U(readWord m(tier0 1)counter));[congruence|].
 destruct(memoFindModel schema m i(W 0))as[|flag[|slot[|steps[|other rest]]]];try discriminate.
 destruct(eqb flag(W 1));congruence.
Qed.
Theorem front_id_lookup_sound array counter schema m table i value:
 FrontTableRelation array counter schema m table->i<>W 18446744073709551615->
 frontIdLookup array counter schema m i=Some value->table i=Some value /\U value<4294967296.
Proof.
 intros[Size Control Prefix Dense[sparse[Sparse Agreement]]]Allowed Run;unfold frontIdLookup in Run.
 destruct(U i<?U(readWord m(tier0 1)counter))eqn:Inside.
 - apply Z.ltb_lt in Inside;injection Run as Value;subst value;apply Dense;exact Inside.
 - apply Z.ltb_ge in Inside;rewrite Agreement by exact Inside.
   destruct(memoFindModel schema m i(W 0))as[|flag[|slot[|steps[|other rest]]]]eqn:Probe;try discriminate.
   destruct(eqb flag(W 1))eqn:Hit;[|discriminate];apply eqb_spec in Hit;subst flag.
   injection Run as Value;subst value.
   destruct(memo_model_hit word word schema frontIdCodec FrontHandleValue m sparse i(W 0)slot steps Sparse Allowed Probe)
    as[found[Bound[Value Fits]]].
   rewrite Value;auto.
Qed.
End AguaLFrontIdLookup.
Print Assumptions AguaLFrontIdLookup.front_id_lookup_invoke.
Print Assumptions AguaLFrontIdLookup.front_id_lookup_sound.
