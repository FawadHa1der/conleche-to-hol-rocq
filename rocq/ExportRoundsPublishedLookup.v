(** The complete source Pages.after specification: invariant preservation and
    lookup equal to the prior/window/counter view, with no stronger SegOK. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysRep ExportRoundsKeyRanks ExportRoundsPages ExportRoundsRank ExportRoundsRankBounds ExportRoundsSegment ExportRoundsSegmentMonotone ExportRoundsSegmentInvariant ExportRoundsWindowRuns ExportRoundsWindowClaim ExportRoundsPushRun ExportRoundsPublishedPages ExportRoundsPublishedInvariant ExportRoundsPublishedOutside ExportRoundsPublishedSlots.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPublishedLookup.
Definition pageView A prior s lo hi j:=if j<?lo then ExportRoundsPages.get A prior j else if j<?hi then ExportRoundsSegment.get A s j else None.
Theorem inside A default prior s news lo hi j:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->news=ExportRoundsPublishedPages.newPages A default prior s->lo<=j<hi->
 ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=ExportRoundsSegment.get A s j.
Proof.
 intros Prior Segment News Range;pose proof(ExportRoundsPublishedInvariant.runs A prior s news lo hi Prior Segment)as[Runs Lookup].
 pose proof(ExportRoundsSegmentInvariant.tables A s lo hi Segment)as Tables.
 pose proof(ExportRoundsSegmentInvariant.monotone A s lo hi Segment)as Mono.
 pose proof(ExportRoundsSegmentInvariant.low A s lo hi Segment)as Low.
 pose proof(ExportRoundsSegmentInvariant.high A s lo hi Segment)as High.
 destruct(ExportRoundsSegmentMonotone.exists_holds A s j ltac:(rewrite Low;lia)ltac:(rewrite Tables,High;lia))as[c[Bound Held]].
 assert(C:c<length(ExportRoundsSegment.keys s))by lia.
 rewrite(ExportRoundsRank.get_eq A _ hi _ j Runs),Lookup,
  (ExportRoundsRankBounds.outside(ExportRoundsPages.runs prior)lo _ j(proj1 Prior)ltac:(lia)).
 cbn[ExportRoundsPushRun.orElse].
 rewrite ExportRoundsWindowClaim.one with(target:=c);[|exact C|lia|].
 2:{intros i I After Different;destruct(ExportRoundsKeys.idx(nth i(ExportRoundsSegment.keys s)ExportRoundsKeys.default)j)as[k|]eqn:Found;[|reflexivity].
    pose proof(ExportRoundsSegmentInvariant.idx_holds A s lo hi i j k Segment I Found)as[IBound[IHeld Rest]].
    pose proof(ExportRoundsSegmentMonotone.unique A s i c j Mono IBound Bound IHeld Held);contradiction. }
 rewrite(ExportRoundsSegmentMonotone.get_holds A s c j Mono Bound Held).
 unfold ExportRoundsSegment.atC;rewrite nth_error_nth' with(d:=ExportRoundsKeys.default)by exact C.
 unfold ExportRoundsKeyRanks.from;destruct(ExportRoundsKeys.idx(nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default)j)as[k|]eqn:Found;[|reflexivity].
 cbn[Nat.leb];apply ExportRoundsPublishedSlots.slot with(default:=default)(lo:=lo)(hi:=hi);try assumption.
 exact(proj1(ExportRoundsKeysRep.idx_sound _ _ _ Found)).
Qed.
Theorem get A default prior s news lo hi j:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->news=ExportRoundsPublishedPages.newPages A default prior s->
 ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=pageView A prior s lo hi j.
Proof.
 intros Prior Segment News;unfold pageView;destruct(j<?lo)eqn:Before.
 - apply Nat.ltb_lt in Before;apply ExportRoundsPublishedOutside.before with(default:=default)(lo:=lo)(hi:=hi);assumption.
 - apply Nat.ltb_ge in Before;destruct(j<?hi)eqn:Inside.
   + apply Nat.ltb_lt in Inside;apply inside with(default:=default)(lo:=lo)(hi:=hi);auto.
   + apply Nat.ltb_ge in Inside;apply ExportRoundsPublishedOutside.above with(lo:=lo)(hi:=hi);assumption.
Qed.
Theorem spec A default prior s news lo hi:ExportRoundsPublishedPages.Inv A prior lo->
 ExportRoundsSegmentInvariant.SegOK A s lo hi->news=ExportRoundsPublishedPages.newPages A default prior s->
 ExportRoundsPublishedPages.Inv A(ExportRoundsPublishedPages.after A prior s news)hi/\
 forall j,ExportRoundsPages.get A(ExportRoundsPublishedPages.after A prior s news)j=pageView A prior s lo hi j.
Proof.
 intros Prior Segment News;split.
 - apply ExportRoundsPublishedInvariant.invariant with(default:=default)(lo:=lo);assumption.
 - intro j;apply get with(default:=default);assumption.
Qed.
End ExportRoundsPublishedLookup.
Print Assumptions ExportRoundsPublishedLookup.spec.
