(** A bounded first eligible original index is exactly the source pick on
    the unused suffix, including the stream obtained after marking it. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront AguaLPrepareSourcePick AguaLPrepareIndexedRows AguaLPrepareIndexedLookup.
Import ListNotations AguaLPrepareSourcePick AguaLPrepareIndexedRows AguaLPrepareIndexedLookup.
Unset Implicit Arguments.
Module AguaLPrepareIndexedChoice.
Theorem declaration_at_split offset(ds:list Declaration)declaration:
 nth_error ds offset=Some declaration->exists before after,ds=before++declaration::after/\List.length before=offset.
Proof.
 revert ds;induction offset as[|offset IH];intros[|first rest]Found;cbn[nth_error]in Found;try discriminate.
 - injection Found as Same;subst first;exists[],rest;split;reflexivity.
 - destruct(IH rest Found)as[before[after[Same Length]]];exists(first::before),after;cbn[app List.length];split;[rewrite Same;reflexivity|rewrite Length;reflexivity].
Qed.
Theorem indexed_choice first ds offset declaration used name:
 nth_error ds offset=Some declaration->used(first+offset)=false->SourcePrepareFront.declares name declaration=true->
 (forall index value,first<=index<first+offset->nth_error ds(index-first)=Some value->
   used index=false->SourcePrepareFront.declares name value=false)->
 SourcePrepareFront.pick name(map snd(unusedRows used(indexedRows first ds)))=
 (Some declaration,map snd(unusedRows(fun index=>Nat.eqb index(first+offset)||used index)(indexedRows first ds))).
Proof.
 intros Found Unused Match Earlier;destruct(declaration_at_split offset ds declaration Found)as[before[after[Same Length]]];subst ds.
 rewrite <-Length;apply indexed_unused_first;[rewrite Length;exact Unused|exact Match|].
 apply Forall_forall;intros[index value]Member Used.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first before)(index,value)Member)as Bound;cbn[fst]in Bound.
 destruct(indexed_row_lookup first before index value Member)as[Low At].
 apply(Earlier index value);[rewrite <-Length;exact Bound| |exact Used].
 rewrite nth_error_app1;[exact At|lia].
Qed.
Theorem indexed_choice_missing first ds used name:
 (forall index value,first<=index<first+List.length ds->nth_error ds(index-first)=Some value->
   used index=false->SourcePrepareFront.declares name value=false)->
 SourcePrepareFront.pick name(map snd(unusedRows used(indexedRows first ds)))=
 (None,map snd(unusedRows used(indexedRows first ds))).
Proof.
 intro Missing;apply indexed_unused_missing,Forall_forall;intros[index value]Member Used.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first ds)(index,value)Member)as Bound;cbn[fst]in Bound.
 destruct(indexed_row_lookup first ds index value Member)as[Low At].
 exact(Missing index value Bound At Used).
Qed.
End AguaLPrepareIndexedChoice.
Print Assumptions AguaLPrepareIndexedChoice.indexed_choice.
