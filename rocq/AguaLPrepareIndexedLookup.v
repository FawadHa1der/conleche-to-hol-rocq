(** Each tagged row denotes its original list position, so source lookup
    and first-match conditions can be recovered from physical index bounds. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront AguaLPrepareSourcePick AguaLPrepareIndexedRows.
Import ListNotations AguaLPrepareSourcePick AguaLPrepareIndexedRows.
Unset Implicit Arguments.
Module AguaLPrepareIndexedLookup.
Theorem indexed_row_lookup first ds index declaration:
 In(index,declaration)(indexedRows first ds)->
 first<=index/\nth_error ds(index-first)=Some declaration.
Proof.
 intro Member;apply In_nth_error in Member;destruct Member as[offset Found].
 rewrite indexed_rows_nth in Found;destruct(nth_error ds offset)as[value|]eqn:At;cbn[option_map]in Found;[|discriminate].
 injection Found as Index Value;subst index value;split;[lia|replace(first+offset-first)with offset by lia;exact At].
Qed.
Theorem indexed_prefix_lookup before ds index declaration:
 In(index,declaration)(indexedRows(List.length before)ds)->
 nth_error(before++ds)index=Some declaration.
Proof.
 intro Member;destruct(indexed_row_lookup _ _ _ _ Member)as[Low At].
 rewrite nth_error_app2 by exact Low;exact At.
Qed.
Theorem indexed_rows_no_duplicate_position first ds:
 NoDup(map fst(indexedRows first ds)).
Proof.
 revert first;induction ds as[|declaration rest IH];intro first;[constructor|].
 cbn[indexedRows map fst];constructor;[|apply IH].
 intro Member;apply in_map_iff in Member;destruct Member as[[index value][Same Member]];cbn[fst]in Same;subst index.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds(S first)rest)(first,value)Member)as Bound;cbn[fst]in Bound;lia.
Qed.
End AguaLPrepareIndexedLookup.
Print Assumptions AguaLPrepareIndexedLookup.indexed_prefix_lookup.
