(** A companion execution places each full statistics update after the
    heartbeat's successful cleanup, as in source checkOne. Publication
    creates a private debt, failures discard the payload, and ordinary
    progress-disabled checks commit immediately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolStatsChanges
 SourcePoolMonitoredStatsChanges SourcePoolStatsSample SourcePoolStatsDelay SourcePoolStatsLedger.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolDeferredStats.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module S:=SourcePoolStatsChanges.
Module L:=SourcePoolStatsLedger.
Module D:=SourcePoolStatsDelay.
Definition Aligned s debts:=L.Aligned(S.stats(M.timed s))(M.gates s)debts.
Definition Transition stride action s before after:=match action with
 |M.Advance w=>match S.samples w(M.timed s)with None=>after=before|Some sample=>
   L.Slot w(if 0<?stride then D.Account(S.index sample)(S.started sample)(S.ended sample)
     else D.Immediate(S.index sample)(S.started sample)(S.ended sample))before after end
 |M.UnlockWorker w=>match nth_error(M.gates s)w with
   |Some(M.Unlock error)=>L.Slot w(L.cleanup_action error)before after|_=>False end
 |_=>after=before end.
Lemma ready s w:M.ready s w=true->nth_error(M.gates s)w=Some M.Ready.
Proof. unfold M.ready;destruct(nth_error(M.gates s)w)as[gate|];[destruct gate|];intro H;try discriminate;reflexivity. Qed.
Theorem step core fe pcs stride t0 action s out events debts:Aligned s debts->
 M.step core fe pcs stride t0 action s=Some(out,events)->
 exists after,Transition stride action s debts after /\ Aligned out after.
Proof.
 intros All Run;pose proof(SourcePoolMonitoredStatsChanges.step _ _ _ _ _ _ _ _ _ Run)as Stats.
 unfold Aligned in All|-*;rewrite Stats;clear Stats.
 unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:unfold Transition,SourcePoolMonitoredStatsChanges.result.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.gates].
 all:repeat match goal with R:M.ready ?st ?w=true|-_=>pose proof(ready st w R)as Ready;clear R end.
 all:try solve[exists debts;split;[reflexivity|exact All]].
 all:try solve[exists debts;split;[reflexivity|eapply L.gate_change;[exact All|eassumption|intros phase Owned;exact Owned]]].
 all:try solve[match goal with Get:nth_error ?gates ?w=Some(M.Unlock ?error)|-_=>exact(L.cleanup _ _ _ w error All Get)end].
 all:match goal with Get:nth_error(M.Q.workers(M.B.pool(T.tasks ?before)))?w=Some ?worker,
 Advance:T.step ?c ?f ?ps(T.Advance ?w)?before=Some ?next,
 Control:M.Q.control ?worker = ?control|-_=>
 destruct(SourcePoolStatsSample.advancing c f ps w before next worker Get Advance)
   as[[time statistics][Local[Allowed Samples]]];rewrite Control in Allowed,Samples;
 cbn[T.timing]in Allowed,Samples;destruct time;cbn[T.allowed S.update]in Allowed,Samples;try discriminate end.
 all:rewrite Samples;cbn[S.index S.started S.ended].
 all:try solve[exists debts;split;[reflexivity|exact All]].
 all:match goal with Local:nth_error(T.locals ?before)?w=Some ?local|-_=>
 pose proof(S.map_lookup _ _ T.stats _ _ _ Local)as GetStats;cbn[T.stats]in GetStats;fold(S.stats before)in GetStats end.
 all:unfold S.change;rewrite GetStats.
 all:first[eapply L.account;[exact All|exact Ready|exact GetStats|repeat eexists;reflexivity]|
   eapply L.immediate;[exact All|exact Ready|exact GetStats]].
Qed.
Theorem initial stride count n:Aligned(M.initial stride count n)(repeat D.initial count).
Proof.
 unfold Aligned,S.stats,M.initial,T.initial;cbn[M.timed M.gates T.locals];rewrite map_repeat;apply L.initial.
Qed.
Inductive Runs core fe pcs stride t0:M.State->list D.State->SourceIOEffects.SourceIOEffects.Trace->M.State->list D.State->Prop:=
 |refl:forall s debts,Runs core fe pcs stride t0 s debts[]s debts
 |more:forall s mid out debts next final action events after,
   M.step core fe pcs stride t0 action s=Some(mid,events)->Transition stride action s debts next->
   Runs core fe pcs stride t0 mid next after out final->
   Runs core fe pcs stride t0 s debts(events++after)out final.
Theorem replay core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 forall debts,Aligned s debts->exists final,Runs core fe pcs stride t0 s debts events out final /\ Aligned out final.
Proof.
 intro Run;induction Run;intros debts Good;[exists debts;split;[constructor|exact Good]|].
 destruct(step _ _ _ _ _ _ _ _ _ _ Good H)as[next[Next AlignedNext]].
 destruct(IHRun next AlignedNext)as[final[Rest AlignedFinal]];exists final;split;[eapply more;eassumption|exact AlignedFinal].
Qed.
Theorem initial_runs core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->
 exists final,Runs core fe pcs stride t0(M.initial stride count n)(repeat D.initial count)events out final /\ Aligned out final.
Proof. intro Run;exact(replay _ _ _ _ _ _ _ _ Run _ (initial stride count n)). Qed.
End SourcePoolDeferredStats.
Print Assumptions SourcePoolDeferredStats.initial_runs.
