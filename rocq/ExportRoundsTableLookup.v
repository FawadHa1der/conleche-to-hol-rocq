(** Rebuilding serial tables from source pages preserves exactly their cut
    lookup behavior, through the actual nested indexed reconstruction loops. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ExportFindSome ExportRoundsRuns ExportRoundsPages ExportRoundsRank ExportRoundsRunInvariant ExportRoundsToTable ExportRoundsRunLookup ExportRoundsTableFold.
Import ListNotations ExportRoundsRuns ExportRoundsRunInvariant.
Unset Implicit Arguments.
Module ExportRoundsTableLookup.
Definition pageValue A p found:=match found with Some position=>ExportRoundsPages.atRank A p position|None=>None end.
Lemma run_lookup A p r cut table index:
 table_get(ExportRoundsToTable.runGo A p r cut(first r)table)index=
 if index<?cut then ExportRoundsRunLookup.overlay A(pageValue A p(rank r index))(table_get table index)else table_get table index.
Proof.
 rewrite ExportRoundsRunLookup.runGo;unfold rank,pageValue,ExportRoundsRunLookup.value.
 destruct((first r<=?index)&&(index<?ending r));destruct(index<?cut);reflexivity.
Qed.
Lemma fold_none A p cut rs:forall table index,Forall(fun r=>rank r index=None)rs->
 table_get(ExportRoundsTableFold.fold A p cut rs table)index=table_get table index.
Proof.
 induction rs as[|r rs IH];intros table index NoneRanks;[reflexivity|].
 inversion NoneRanks;subst;cbn[ExportRoundsTableFold.fold];rewrite IH by assumption.
 rewrite run_lookup,H1;destruct(index<?cut);reflexivity.
Qed.
Lemma after_none r rs index position:Forall(fun next=>ending r<=first next)rs->rank r index=Some position->
 Forall(fun next=>rank next index=None)rs.
Proof.
 intros After Present;apply rank_present in Present as[Inside Value].
 eapply Forall_impl;[|exact After];intros next Bound.
 destruct(rank next index)as[value|]eqn:Other;[|reflexivity];apply rank_present in Other as[OtherInside OtherValue];cbn in Bound;lia.
Qed.
Theorem fold_lookup A p cut rs:forall table index,Separated rs->
 table_get(ExportRoundsTableFold.fold A p cut rs table)index=
 if index<?cut then ExportRoundsRunLookup.overlay A(pageValue A p(ExportRoundsRank.findRank rs index))(table_get table index)
 else table_get table index.
Proof.
 induction rs as[|r rs IH];intros table index Separate.
 - destruct(index<?cut);reflexivity.
 - destruct Separate as[After Tail];cbn[ExportRoundsTableFold.fold].
   destruct(rank r index)as[position|]eqn:Found.
   + rewrite fold_none by(eapply after_none;eassumption).
     rewrite run_lookup;unfold ExportRoundsRank.findRank;cbn[ExportFindSome.find];rewrite Found;reflexivity.
   + rewrite IH by exact Tail;rewrite run_lookup,Found.
     unfold ExportRoundsRank.findRank;cbn[ExportFindSome.find];rewrite Found.
     destruct(index<?cut);reflexivity.
Qed.
Theorem linear A p cut index:Separated(ExportRoundsPages.runs p)->
 table_get(ExportRoundsToTable.toTable A p cut)index=
 if index<?cut then pageValue A p(ExportRoundsRank.findRank(ExportRoundsPages.runs p)index)else None.
Proof.
 intro Separate;rewrite ExportRoundsTableFold.toTable,fold_lookup by assumption.
 destruct(index<?cut);[|reflexivity];cbn[table_get];destruct(pageValue A p(ExportRoundsRank.findRank(ExportRoundsPages.runs p)index));reflexivity.
Qed.
Theorem get A p cut bound size index:RunsOK(ExportRoundsPages.runs p)bound size->
 table_get(ExportRoundsToTable.toTable A p cut)index=if index<?cut then ExportRoundsPages.get A p index else None.
Proof.
 intro OK;rewrite linear by exact(proj1 OK);rewrite(ExportRoundsRank.get_eq A p bound size index OK);reflexivity.
Qed.
End ExportRoundsTableLookup.
Print Assumptions ExportRoundsTableLookup.get.
