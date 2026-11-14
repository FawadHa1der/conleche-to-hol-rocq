(** Each published window rank resolves to its original completed chunk slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsPages ExportRoundsSegment ExportRoundsSegmentInvariant ExportRoundsRankStarts ExportRoundsByRank ExportRoundsPageBuild ExportRoundsPublishedPages.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPublishedSlots.
Theorem rank_range A(s:ExportRoundsSegment.Seg A)base c k:c<length(ExportRoundsSegment.keys s)->
 k<ExportRoundsKeys.count(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)->
 base<=ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+k<ExportRoundsByRank.rEnd A s base.
Proof.
 intros C K;rewrite ExportRoundsByRank.ending.
 pose proof(ExportRoundsRankStarts.mono(ExportRoundsSegment.keys s)base 0 c ltac:(lia))as Low.
 pose proof(ExportRoundsRankStarts.mono(ExportRoundsSegment.keys s)base(S c)(length(ExportRoundsSegment.keys s))ltac:(lia))as High.
 cbn[ExportRoundsRankStarts.spec]in Low,High;lia.
Qed.
Theorem slot A default prior s news lo hi c k:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->news=ExportRoundsPublishedPages.newPages A default prior s->
 c<length(ExportRoundsSegment.keys s)->k<ExportRoundsKeys.count(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)->
 ExportRoundsPages.atRank A(ExportRoundsPublishedPages.after A prior s news)
 (nth c(ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior))0+k)=ExportRoundsSegment.getAt A s c k.
Proof.
 intros Prior Segment News C K;pose proof(ExportRoundsSegmentInvariant.tables A s lo hi Segment)as Tables.
 rewrite(proj2(ExportRoundsRankStarts.correct(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior)))by lia.
 pose proof(rank_range A s(ExportRoundsPages.count prior)c k C K)as[Low High].
 rewrite(ExportRoundsPublishedPages.at_rank A default prior s news lo _ Prior Tables News).
 assert(Old:(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior)c+k<?ExportRoundsPages.count prior)=false)by(apply Nat.ltb_ge;exact Low).
 assert(New:(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)(ExportRoundsPages.count prior)c+k<?ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior))=true)by(apply Nat.ltb_lt;exact High).
 rewrite Old,New,ExportRoundsByRank.get_slot with(key:=nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)by(auto;apply nth_error_nth';exact C).
 destruct(ExportRoundsSegmentInvariant.full A s lo hi Segment c C k K)as[value Value];rewrite Value;reflexivity.
Qed.
End ExportRoundsPublishedSlots.
Print Assumptions ExportRoundsPublishedSlots.slot.
