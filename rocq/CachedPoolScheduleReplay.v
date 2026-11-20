(** Every interleaved scheduler worker replays the exact source finite
    checkWorker computation at its own recorded claim/limit observations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne CachedPoolWorker
 CachedPoolExecution CachedPoolRawEvidence CachedPoolSchedule.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleReplay.
Import CachedPoolSchedule.
Section Program.
Variables(mode:CheckMode)(fe:SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition Replay t:=match phase t with
 |Done=>CachedPoolWorker.run mode fe pcs(S(length pcs))(claims t)[]=Some(rows t)
 |Idle=>forall suffix,CachedPoolWorker.run mode fe pcs(S(length pcs))(claims t++suffix)[]=
   CachedPoolWorker.run mode fe pcs(remaining t)suffix(rows t)
 |Claimed _|Read _ _=>forall suffix,CachedPoolWorker.run mode fe pcs(S(length pcs))(claims t++suffix)[]=
   CachedPoolWorker.run mode fe pcs(S(remaining t))suffix(rows t)end.
Definition Holds s:=Forall Replay(workers s).
Lemma initial_holds count:Holds(initial count(length pcs)).
Proof.
 unfold Holds,initial;cbn[workers];induction count;constructor;[intro;reflexivity|exact IHcount].
Qed.
Lemma found s w t:Holds s->nth_error(workers s)w=Some t->Replay t.
Proof.
 intros All At;apply Forall_forall with(x:=t)in All;[exact All|eapply nth_error_In;exact At].
Qed.
Theorem tick_preserves s w out:Holds s->tick mode fe pcs w s=Some out->Holds out.
Proof.
 intros Before Run;unfold tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 pose proof(found s w t Before At)as Local.
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in *.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate];
 cbn[Replay phase remaining claims rows]in Local.
 - inversion Run;subst out;unfold Holds,update;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Before|].
   change(CachedPoolWorker.run mode fe pcs(S(length pcs))history[]=Some result).
   specialize(Local[]);rewrite app_nil_r in Local;exact Local.
 - destruct(nth_error pcs(cursor s))as[pc|]eqn:Record;inversion Run;subst out;unfold Holds;cbn[workers];
   apply CachedPoolRawEvidence.set_forall;[exact Before| |exact Before|].
   + exact Local.
   + change(CachedPoolWorker.run mode fe pcs(S(length pcs))(history++[(cursor s,0)])[]=Some result).
     rewrite(Local[(cursor s,0)]);cbn[CachedPoolWorker.run];rewrite Record;reflexivity.
 - inversion Run;subst out;unfold Holds,update;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Before|exact Local].
 - destruct(nth_error pcs k)as[pc|]eqn:Record;[|discriminate].
   inversion Run;subst out;unfold Holds;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Before|].
   intro suffix;change(CachedPoolWorker.run mode fe pcs(S(length pcs))((history++[(k,observed)])++suffix)[]=
    CachedPoolWorker.run mode fe pcs fuel suffix(fst(CachedPoolOne.raw mode fe k pc observed result))).
   rewrite<-app_assoc;cbn[app];rewrite(Local((k,observed)::suffix));cbn[CachedPoolWorker.run];rewrite Record;reflexivity.
Qed.
Theorem runs s out:Holds s->Runs mode fe pcs s out->Holds out.
Proof.
 intros Before Trace;induction Trace;[exact Before|apply IHTrace;exact(tick_preserves s w mid Before H)].
Qed.
Lemma gathered ts:Forall Replay ts->Forall(fun t=>done t=true)ts->forall acc,
 CachedPoolExecution.gather mode fe pcs(map claims ts)acc=Some(rev(map rows ts)++acc).
Proof.
 intros Replays Finished;induction Replays as[|t ts Head Rest IH];intro acc;[reflexivity|].
 inversion Finished as[|t' ts' This Others];subst.
 destruct t as[fuel stage history result];destruct stage;try discriminate.
 cbn[Replay phase claims rows]in Head;cbn[map CachedPoolExecution.gather claims rows];rewrite Head,IH by exact Others.
 cbn[rev];rewrite<-app_assoc;reflexivity.
Qed.
Theorem finished_gather count out:Runs mode fe pcs(initial count(length pcs))out->finished out=true->
 CachedPoolExecution.gather mode fe pcs(streams out)[]=Some(groups out).
Proof.
 intros Trace Finished;unfold finished in Finished.
 pose proof(proj1(@forallb_forall Worker done(workers out))Finished)as Checks.
 assert(All:Forall(fun t=>done t=true)(workers out))by(apply Forall_forall;exact Checks).
 unfold streams,groups;rewrite(gathered(workers out)(runs _ _ (initial_holds count)Trace)All[]),app_nil_r;reflexivity.
Qed.
End Program.
End CachedPoolScheduleReplay.
Print Assumptions CachedPoolScheduleReplay.finished_gather.
