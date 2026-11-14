(** Finished window publication preserves earlier indices and rejects later ones. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsPages ExportRoundsRank ExportRoundsRankBounds ExportRoundsSegment ExportRoundsSegmentInvariant ExportRoundsWindowRuns ExportRoundsWindowClaim ExportRoundsPushRun ExportRoundsPublishedPages ExportRoundsPublishedInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPublishedOutside.
Theorem claim_outside A s lo hi st j:ExportRoundsSegmentInvariant.SegOK A s lo hi->j<lo\/hi<=j->
 ExportRoundsWindowRuns.claim(ExportRoundsSegment.keys s)st j 0=None.
Proof.
 intros OK Outside;apply ExportRoundsWindowClaim.none;intros c C After.
 destruct(ExportRoundsKeys.idx(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)j)as[k|]eqn:Found;[|reflexivity].
 pose proof(ExportRoundsSegmentInvariant.index_range A s lo hi c j k OK C Found);lia.
Qed.
Theorem before A default prior s news lo hi j:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->news=ExportRoundsPublishedPages.newPages A default prior s->j<lo->
 ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=ExportRoundsPages.get A prior j.
Proof.
 intros Prior Segment News Before;pose proof(ExportRoundsPublishedInvariant.runs A prior s news lo hi Prior Segment)as[Runs Lookup].
 rewrite(ExportRoundsRank.get_eq A _ hi _ j Runs),Lookup,claim_outside with(lo:=lo)(hi:=hi)by(auto;lia).
 rewrite(ExportRoundsRank.get_eq A prior lo _ j(proj1 Prior));unfold ExportRoundsPushRun.orElse.
 destruct(ExportRoundsRank.findRank(ExportRoundsPages.runs prior)j)as[r|]eqn:Found;[|reflexivity].
 pose proof(ExportRoundsRankBounds.present _ lo _ j r(proj1 Prior)Found)as[Bound Rank].
 rewrite(ExportRoundsPublishedPages.at_rank A default prior s news lo r Prior(ExportRoundsSegmentInvariant.tables A s lo hi Segment)News).
 assert(Old:(r<?ExportRoundsPages.count prior)=true)by(apply Nat.ltb_lt;exact Rank);rewrite Old;reflexivity.
Qed.
Theorem above A prior s news lo hi j:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->hi<=j->ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=None.
Proof.
 intros Prior Segment Above;pose proof(ExportRoundsPublishedInvariant.runs A prior s news lo hi Prior Segment)as[Runs Lookup].
 rewrite(ExportRoundsRank.get_eq A _ hi _ j Runs),ExportRoundsRankBounds.outside with(bound:=hi)(size:=ExportRoundsPages.count(ExportRoundsPublishedPages.after A prior s news))by assumption;reflexivity.
Qed.
End ExportRoundsPublishedOutside.
Print Assumptions ExportRoundsPublishedOutside.before.
Print Assumptions ExportRoundsPublishedOutside.above.
