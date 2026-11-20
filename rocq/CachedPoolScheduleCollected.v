(** Every completed nonempty worker schedule collects exactly the serial
    first verdict. Claim coverage, captured failure limits and exact row
    provenance are derived from the transition computation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolResults CachedPoolExecution CachedPoolRowOrigins
 CachedPoolMergeOrigins CachedPoolMergePresence CachedPoolCollectExact CachedPoolCovered CachedPoolSchedule
 CachedPoolScheduleReplay CachedPoolScheduleRows CachedPoolScheduleBounds CachedPoolScheduleClaims
 CachedPoolScheduleLimit CachedPoolScheduleCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleCollected.
Import CachedPoolSchedule.
Lemma reversed_member ts entry:In entry(CachedPoolScheduleRows.all ts)->In entry(concat(rev(map rows ts))).
Proof.
 intro Member;apply in_concat in Member as[rs[Group Value]];apply in_concat;exists rs;split;[|exact Value].
 apply(proj1(in_rev(map rows ts)rs));exact Group.
Qed.
Lemma finished_phase s t:finished s=true->In t(workers s)->phase t=Done.
Proof.
 intros Finished Member;unfold finished in Finished.
 pose proof(proj1(@forallb_forall Worker done(workers s))Finished t Member)as This.
 unfold done in This;destruct(phase t);try discriminate;reflexivity.
Qed.
Section Program.
Variables(mode:CheckMode)(fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending)(count:nat).
Hypothesis Count:0<count.
Theorem rows_cover out:Runs mode fe pcs(initial count(length pcs))out->finished out=true->
 forall k,k<length pcs->CachedPoolScheduleCoverage.Covered(workers out)k.
Proof.
 intros Trace Finished k Inside.
 pose proof(CachedPoolScheduleBounds.runs mode fe pcs _ out
  (CachedPoolScheduleBounds.initial_holds count(length pcs))Trace)as Bounds.
 assert(Nonempty:workers out<>[]).
 {intro Empty;pose proof(CachedPoolScheduleBounds.runs_size mode fe pcs _ out Trace)as Size.
  rewrite Empty in Size;cbn[initial workers length]in Size;rewrite repeat_length in Size;lia. }
 pose proof(CachedPoolScheduleBounds.finished_past(length pcs)out Bounds Nonempty Finished)as Past.
 assert(Initial:CachedPoolScheduleClaims.Covers(initial count(length pcs)))by(intros j Bound;cbn[initial cursor]in Bound;lia).
 destruct(CachedPoolScheduleClaims.runs mode fe pcs _ out Initial Trace k ltac:(lia))as[t[Member Assigned]].
 unfold CachedPoolScheduleClaims.Assigned in Assigned;rewrite(finished_phase out t Finished Member)in Assigned.
 destruct Assigned as[Recorded|Impossible];[|contradiction].
 apply in_map_iff in Recorded as[[j observed][Equal Record]];cbn[fst]in Equal;subst j.
 pose proof(CachedPoolScheduleCoverage.runs mode fe pcs _ out
  (CachedPoolScheduleLimit.initial_holds count(length pcs))
  (CachedPoolScheduleCoverage.initial_holds count(length pcs))Trace)as Certificates.
 apply Forall_forall with(x:=t)in Certificates;[exact(Certificates k observed Record Inside)|exact Member].
Qed.
Theorem collected out:Runs mode fe pcs(initial count(length pcs))out->finished out=true->
 CachedPoolExecution.run mode fe pcs(streams out)=Some(CachedPending.walk mode fe pcs).
Proof.
 intros Trace Finished.
 pose proof(CachedPoolScheduleReplay.finished_gather mode fe pcs count out Trace Finished)as Gather.
 pose proof(CachedPoolRowOrigins.gather mode fe pcs(streams out)[](groups out)(Forall_nil _)Gather)as Origins.
 set(tab:=CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))(groups out)).
 assert(Consistent:CachedPoolCollectExact.Consistent mode fe pcs 0 tab).
 {pose proof(CachedPoolMergeOrigins.merge mode fe pcs(groups out)(repeat None(length pcs))Origins
   (CachedPoolMergeOrigins.initial mode fe pcs(length pcs)))as Table.
  intros i pc r At Slot;destruct(Table i r Slot)as[other[At' Value]].
  rewrite At in At';injection At';intro;subst other;exact Value. }
 assert(Coverage:CachedPoolCovered.Covers(length pcs)tab).
 {intros k Inside;destruct(rows_cover out Trace Finished k Inside)as[[r Member]|[j[error[Bound Member]]]].
  - exists k,r;split;[lia|split;[|left;reflexivity]].
    eapply CachedPoolMergePresence.exact_row;[exact Origins|apply reversed_member;exact Member].
  - exists j,(inl error);split;[exact Bound|split;[|right;exists error;reflexivity]].
    eapply CachedPoolMergePresence.exact_row;[exact Origins|apply reversed_member;exact Member]. }
 unfold CachedPoolExecution.run;rewrite Gather.
 change(Some(CachedPending.collect pcs tab 0)=Some(CachedPending.walk mode fe pcs)).
 rewrite(CachedPoolCovered.collect pcs mode fe 0 tab Consistent Coverage);reflexivity.
Qed.
End Program.
End CachedPoolScheduleCollected.
Print Assumptions CachedPoolScheduleCollected.collected.
