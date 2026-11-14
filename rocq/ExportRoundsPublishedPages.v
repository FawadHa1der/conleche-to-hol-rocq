(** Exact Pages.after and its complete old/new/outside rank lookup law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsRunInvariant ExportRoundsSegment ExportRoundsRankStarts ExportRoundsByRank ExportRoundsWindowRuns ExportRoundsPageBuild ExportRoundsPageSlices ExportRoundsPageSplice.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPublishedPages.
Definition Inv A(prior:ExportRoundsPages.Pages A)bound:=
 ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs prior)bound(ExportRoundsPages.count prior)/\
 (forall j,j<ExportRoundsPages.count prior->exists value,ExportRoundsPages.atRank A prior j=Some value)/\
 ExportRoundsPages.count prior/4096<=length(ExportRoundsPages.pages prior).
Definition after A(prior:ExportRoundsPages.Pages A)(s:ExportRoundsSegment.Seg A)news:=
 let st:=ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior)in
 ExportRoundsPages.mkPages A
 (firstn(ExportRoundsPages.count prior/4096)(ExportRoundsPages.pages prior)++news)
 (ExportRoundsWindowRuns.go(ExportRoundsSegment.keys s)st 0(ExportRoundsPages.runs prior))
 (nth(length(ExportRoundsSegment.keys s))st 0).
Definition newPages A default prior s:=
 let lo:=ExportRoundsPages.count prior in let hi:=ExportRoundsByRank.rEnd A s lo in
 ExportRoundsPageSlices.pagesSlice A default prior(ExportRoundsByRank.byRank A s lo)lo hi(lo/4096)((hi+4095)/4096).
Theorem increases A(s:ExportRoundsSegment.Seg A)base:base<=ExportRoundsByRank.rEnd A s base.
Proof.
 rewrite ExportRoundsByRank.ending;pose proof(ExportRoundsRankStarts.mono(ExportRoundsSegment.keys s)base 0(length(ExportRoundsSegment.keys s))ltac:(lia))as Mono.
 cbn[ExportRoundsRankStarts.spec]in Mono;exact Mono.
Qed.
Theorem at_rank A default prior s news bound r:Inv A prior bound->
 length(ExportRoundsSegment.tabs s)=length(ExportRoundsSegment.keys s)->news=newPages A default prior s->
 ExportRoundsPages.atRank A(after A prior s news)r=
 if r<?ExportRoundsPages.count prior then ExportRoundsPages.atRank A prior r else
 if r<?ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)then
 Some(ExportRoundsPageBuild.value A default(ExportRoundsSegment.get A(ExportRoundsByRank.byRank A s(ExportRoundsPages.count prior))r))else None.
Proof.
 intros[Runs[Full Cover]]Length->;rewrite ExportRoundsPages.page_index.
 change(ExportRoundsPageSplice.lookup A(ExportRoundsPageSplice.splice A prior(ExportRoundsPages.count prior)(newPages A default prior s))r=
 if r<?ExportRoundsPages.count prior then ExportRoundsPages.atRank A prior r else
 if r<?ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)then
 Some(ExportRoundsPageBuild.value A default(ExportRoundsSegment.get A(ExportRoundsByRank.byRank A s(ExportRoundsPages.count prior))r))else None).
 unfold newPages;apply ExportRoundsPageSplice.get.
 - apply increases.
 - apply ExportRoundsByRank.ordered.
 - cbn[ExportRoundsByRank.byRank ExportRoundsSegment.tabs ExportRoundsSegment.starts].
   rewrite(proj1(ExportRoundsRankStarts.correct(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior)));lia.
 - exact Cover.
 - exact Full.
Qed.
End ExportRoundsPublishedPages.
Print Assumptions ExportRoundsPublishedPages.at_rank.
