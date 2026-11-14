(** Actual page publication preserves the complete source finished-table invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsPages ExportRoundsRunInvariant ExportRoundsRank ExportRoundsSegment ExportRoundsSegmentMonotone ExportRoundsSegmentInvariant ExportRoundsRankStarts ExportRoundsByRank ExportRoundsWindowRuns ExportRoundsWindowRanks ExportRoundsPushRun ExportRoundsPageSlices ExportRoundsPageArithmetic ExportRoundsPublishedPages.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPublishedInvariant.
Lemma rank_steps ks base:ExportRoundsWindowRanks.RankSteps ks(ExportRoundsRankStarts.starts ks base).
Proof.
 intros c Bound;pose proof(ExportRoundsRankStarts.correct ks base)as[Len Lookup].
 rewrite !Lookup by lia;reflexivity.
Qed.
Theorem runs A prior s news lo hi:ExportRoundsPublishedPages.Inv A prior lo->ExportRoundsSegmentInvariant.SegOK A s lo hi->
 ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs(ExportRoundsPublishedPages.after A prior s news))hi
  (ExportRoundsPages.count(ExportRoundsPublishedPages.after A prior s news))/\forall j,
 ExportRoundsRank.findRank(ExportRoundsPages.runs(ExportRoundsPublishedPages.after A prior s news))j=
 ExportRoundsPushRun.orElse _ (ExportRoundsRank.findRank(ExportRoundsPages.runs prior)j)
  (ExportRoundsWindowRuns.claim(ExportRoundsSegment.keys s)
    (ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior))j 0).
Proof.
 intros[Old[Full Cover]][Tables Mono Low High Keys All].
 pose proof(ExportRoundsRankStarts.correct(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior))as[Length Lookup].
 assert(Start:ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs prior)
  (nth 0(ExportRoundsSegment.starts s)0)
  (nth 0(ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior))0)).
 {rewrite Low,Lookup by lia;exact Old. }
 pose proof(ExportRoundsWindowRanks.spec(ExportRoundsSegment.keys s)
  (ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior))
  (fun c=>nth c(ExportRoundsSegment.starts s)0)0(ExportRoundsPages.runs prior)Keys
  ltac:(intros i I;apply Mono;lia)(rank_steps _ _)ltac:(lia)Start)as Result.
 cbn in Result;rewrite High in Result;exact Result.
Qed.
Theorem invariant A default prior s news lo hi:ExportRoundsPublishedPages.Inv A prior lo->ExportRoundsSegmentInvariant.SegOK A s lo hi->
 news=ExportRoundsPublishedPages.newPages A default prior s->
 ExportRoundsPublishedPages.Inv A(ExportRoundsPublishedPages.after A prior s news)hi.
Proof.
 intros Prior Segment News;pose proof(runs A prior s news lo hi Prior Segment)as[Runs Lookup];split;[exact Runs|].
 pose proof(ExportRoundsSegmentInvariant.tables A s lo hi Segment)as Tables.
 destruct Prior as[Old[Full Cover]];split.
 - intros r Bound;rewrite(ExportRoundsPublishedPages.at_rank A default prior s news lo r(conj Old(conj Full Cover))Tables News).
   destruct(r<?ExportRoundsPages.count prior)eqn:Before.
   + apply Nat.ltb_lt in Before;apply Full;exact Before.
   + change(r<ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))in Bound.
     assert(Inside:(r<?ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))=true)by(apply Nat.ltb_lt;exact Bound).
     rewrite Inside;eauto.
 - subst news;change(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)/4096<=
   length(firstn(ExportRoundsPages.count prior/4096)(ExportRoundsPages.pages prior)++ExportRoundsPublishedPages.newPages A default prior s)).
   rewrite length_app,length_firstn;unfold ExportRoundsPublishedPages.newPages;rewrite ExportRoundsPageSlices.size.
   pose proof(ExportRoundsPublishedPages.increases A s(ExportRoundsPages.count prior))as Increase.
   pose proof(ExportRoundsPageArithmetic.floor_cut 4096(ExportRoundsPages.count prior)(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))ltac:(lia)Increase)as Cut.
   pose proof(ExportRoundsPageArithmetic.floor_cut 4096(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))ltac:(lia)ltac:(lia))as Floor.
   change(ExportRoundsPages.count prior/4096<=(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)+4095)/4096)in Cut.
   change(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)/4096<=(ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)+4095)/4096)in Floor;lia.
Qed.
End ExportRoundsPublishedInvariant.
Print Assumptions ExportRoundsPublishedInvariant.invariant.
