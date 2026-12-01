(** The source remaining stream keeps the actual declaration indices, in
    order. Removing one chosen row is exactly marking its unique index. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront AguaLPrepareSourcePick.
Import ListNotations AguaLPrepareSourcePick.
Unset Implicit Arguments.
Module AguaLPrepareIndexedRows.
Fixpoint indexedRows first(ds:list Declaration):list row:=match ds with
 |[]=>[]|d::rest=>(first,d)::indexedRows(S first)rest end.
Theorem indexed_rows_names first ds:map snd(indexedRows first ds)=ds.
Proof. revert first;induction ds;intro first;cbn[indexedRows map snd];[reflexivity|rewrite IHds;reflexivity]. Qed.
Theorem indexed_rows_append first before after:
 indexedRows first(before++after)=indexedRows first before++indexedRows(first+List.length before)after.
Proof.
 revert first;induction before as[|d rest IH];intro first;cbn[app indexedRows List.length];[rewrite Nat.add_0_r;reflexivity|].
 rewrite IH;replace(S first+List.length rest)with(first+S(List.length rest))by lia;reflexivity.
Qed.
Theorem indexed_rows_bounds first ds:
 Forall(fun item=>first<=fst item<first+List.length ds)(indexedRows first ds).
Proof.
 revert first;induction ds as[|d rest IH];intro first;[constructor|].
 cbn[indexedRows List.length];constructor;[cbn[fst];lia|].
 apply Forall_forall;intros item Member;pose proof(proj1(Forall_forall _ _)(IH(S first))item Member)as[Low High];lia.
Qed.
Theorem indexed_rows_nth first ds offset:
 nth_error(indexedRows first ds)offset=option_map(fun d=>(first+offset,d))(nth_error ds offset).
Proof.
 revert first offset;induction ds as[|d rest IH];intros first[|offset];cbn[indexedRows nth_error option_map];try reflexivity.
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IH;replace(S first+offset)with(first+S offset)by lia;reflexivity.
Qed.
Theorem indexed_unused_first first before declaration after used name:
 used(first+List.length before)=false->SourcePrepareFront.declares name declaration=true->
 Forall(fun item=>used(fst item)=false->SourcePrepareFront.declares name(snd item)=false)(indexedRows first before)->
 SourcePrepareFront.pick name(map snd(unusedRows used(indexedRows first(before++declaration::after))))=
 (Some declaration,map snd(unusedRows(fun index=>Nat.eqb index(first+List.length before)||used index)
    (indexedRows first(before++declaration::after)))).
Proof.
 intros Unused Match Earlier;rewrite indexed_rows_append;cbn[indexedRows].
 rewrite pick_row_source.
 pose proof(unused_rows_first name(indexedRows first before)(first+List.length before,declaration)(indexedRows(S(first+List.length before))after)used Unused Earlier Match)as Picked.
 pose proof(f_equal(fun result:option row*list row=>(option_map snd(fst result),map snd(snd result)))Picked)as Result.
 cbn[fst snd option_map]in Result;etransitivity;[exact Result|].
 f_equal;f_equal;symmetry;apply(unused_rows_mark(indexedRows first before)(first+List.length before,declaration)(indexedRows(S(first+List.length before))after)used);[exact Unused|].
 apply Forall_app;split;apply Forall_forall;intros item Member.
 - pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first before)item Member)as[Low High];cbn[fst]in Low,High|-*;lia.
 - pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds(S(first+List.length before))after)item Member)as[Low High];cbn[fst]in Low,High|-*;lia.
Qed.
Theorem indexed_unused_missing first ds used name:
 Forall(fun item=>used(fst item)=false->SourcePrepareFront.declares name(snd item)=false)(indexedRows first ds)->
 SourcePrepareFront.pick name(map snd(unusedRows used(indexedRows first ds)))=
 (None,map snd(unusedRows used(indexedRows first ds))).
Proof.
 intro Missing;rewrite pick_row_source.
 assert(None:pickRow name(unusedRows used(indexedRows first ds))=(None,unusedRows used(indexedRows first ds))).
 { apply pick_row_none,Forall_forall;intros item Member;apply filter_In in Member;destruct Member as[Member Keep].
   apply(proj1(Forall_forall _ _)Missing item Member);apply negb_true_iff in Keep;exact Keep. }
 rewrite None;reflexivity.
Qed.
End AguaLPrepareIndexedRows.
Print Assumptions AguaLPrepareIndexedRows.indexed_unused_first.
Print Assumptions AguaLPrepareIndexedRows.indexed_unused_missing.
