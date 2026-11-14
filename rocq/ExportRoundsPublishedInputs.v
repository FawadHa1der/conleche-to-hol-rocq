(** Exact upstream page-array premises and joined owner slices discharge the
    concrete finished-table publication specification. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsSegment ExportRoundsSegmentInvariant ExportRoundsByRank ExportRoundsPageBuild ExportRoundsPageSlices ExportRoundsPagePartition ExportRoundsPageArithmetic ExportRoundsPublishedPages ExportRoundsPublishedLookup.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPublishedInputs.
Theorem source_inputs A default prior s news:
 length news=ExportRoundsPageSlices.pagesCount(ExportRoundsPages.count prior)(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))->
 (forall i,i<length news->nth i news[]=ExportRoundsPageBuild.pageOf A default prior
  (ExportRoundsByRank.byRank A s(ExportRoundsPages.count prior))(ExportRoundsPages.count prior)
  (ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))(ExportRoundsPageSlices.pagesFrom(ExportRoundsPages.count prior)+i))->
 news=ExportRoundsPublishedPages.newPages A default prior s.
Proof.
 intros Size Entries;unfold ExportRoundsPublishedPages.newPages;unfold ExportRoundsPageSlices.pagesCount in Size.
 apply nth_error_ext;intro i;destruct(Nat.lt_ge_cases i(length news)).
 - rewrite(@nth_error_nth' (list A)news i[]H),Entries by exact H.
   rewrite ExportRoundsPageSlices.slot by lia;reflexivity.
 - assert(Missing:nth_error news i=None)by(apply nth_error_None;exact H);rewrite Missing;symmetry.
   apply nth_error_None;rewrite ExportRoundsPageSlices.size;lia.
Qed.
Theorem source_spec A default prior s news lo hi:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->
 length news=ExportRoundsPageSlices.pagesCount(ExportRoundsPages.count prior)(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))->
 (forall i,i<length news->nth i news[]=ExportRoundsPageBuild.pageOf A default prior
  (ExportRoundsByRank.byRank A s(ExportRoundsPages.count prior))(ExportRoundsPages.count prior)
  (ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))(ExportRoundsPageSlices.pagesFrom(ExportRoundsPages.count prior)+i))->
 ExportRoundsPublishedPages.Inv A(ExportRoundsPublishedPages.after A prior s news)hi/\forall j,
 ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=ExportRoundsPublishedLookup.pageView A prior s lo hi j.
Proof.
 intros Prior Segment Size Entries;apply ExportRoundsPublishedLookup.spec with(default:=default);try assumption.
 apply source_inputs;assumption.
Qed.
Theorem owner_pages A default prior s owners:0<owners->
 ExportRoundsPagePartition.join _ (ExportRoundsPageSlices.finSlice A default prior s owners)owners=
 ExportRoundsPublishedPages.newPages A default prior s.
Proof.
 intro Owners;unfold ExportRoundsPageSlices.finSlice,ExportRoundsPublishedPages.newPages.
 rewrite ExportRoundsPagePartition.pages_join by exact Owners.
 unfold ExportRoundsPageSlices.pagesFrom,ExportRoundsPageSlices.pagesCount.
 pose proof(ExportRoundsPublishedPages.increases A s(ExportRoundsPages.count prior))as Increase.
 pose proof(ExportRoundsPageArithmetic.floor_cut 4096(ExportRoundsPages.count prior)(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))ltac:(lia)Increase)as Bound.
 change(ExportRoundsPages.count prior/4096<=(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)+4095)/4096)in Bound.
 replace(ExportRoundsPages.count prior/4096+((ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)+4095)/4096-ExportRoundsPages.count prior/4096))with
 ((ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)+4095)/4096)by lia;reflexivity.
Qed.
Theorem owner_spec A default prior s lo hi owners:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->0<owners->
 let news:=ExportRoundsPagePartition.join _ (ExportRoundsPageSlices.finSlice A default prior s owners)owners in
 ExportRoundsPublishedPages.Inv A(ExportRoundsPublishedPages.after A prior s news)hi/\forall j,
 ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=ExportRoundsPublishedLookup.pageView A prior s lo hi j.
Proof.
 intros Prior Segment Owners;apply ExportRoundsPublishedLookup.spec with(default:=default);try assumption.
 apply owner_pages;exact Owners.
Qed.
End ExportRoundsPublishedInputs.
Print Assumptions ExportRoundsPublishedInputs.source_spec.
Print Assumptions ExportRoundsPublishedInputs.owner_spec.
