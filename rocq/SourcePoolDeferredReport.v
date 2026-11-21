(** All ordered wait replies and the final report are reconstructed from
    statistics committed after successful heartbeat cleanup. The earlier
    internal calculation has no effect on any observed worker payload. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolDeferredStats SourcePoolDeferredWait
 SourcePoolStatsDelay SourcePoolWaitResults SourcePoolWaitIO SourcePoolMonitoredSize SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolDeferredReport.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module D:=SourcePoolStatsDelay.
Module L:=SourcePoolDeferredStats.
Module W:=SourcePoolWaitResults.
Definition reply action s debts:=match action with M.Wait=>SourcePoolDeferredWait.reply s debts|_=>None end.
Definition listed(value:option W.Reply):=match value with None=>[]|Some value=>[value]end.
Lemma unchanged core fe pcs stride t0 action s out events:action<>M.Wait->
 M.step core fe pcs stride t0 action s=Some(out,events)->M.waited out=M.waited s.
Proof.
 intros Other Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:try solve[exfalso;apply Other;reflexivity].
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end;reflexivity.
Qed.
Theorem step core fe pcs stride t0 action s out events debts:L.Aligned s debts->
 M.step core fe pcs stride t0 action s=Some(out,events)->
 M.waited out=W.gather(listed(reply action s debts))(M.waited s).
Proof.
 intros All Run;destruct action;cbn[reply listed W.gather].
 all:try solve[match goal with H:M.step ?c ?f ?ps ?stride ?t0 ?a ?before=Some(?next,?events)|-_=>
 exact(unchanged c f ps stride t0 a before next events ltac:(intro Bad;discriminate)H)end].
 unfold M.step in Run;destruct(T.phase(M.timed s));try discriminate.
 unfold M.pure,option_map in Run;destruct(M.wait s)as[next|]eqn:Wait;[|discriminate].
 injection Run;intros;subst.
 destruct(SourcePoolDeferredWait.waited _ _ _ All Wait)as[value[Reply Exact]].
 rewrite Reply;exact Exact.
Qed.
Lemma gather_app first last acc:W.gather(first++last)acc=W.gather last(W.gather first acc).
Proof. revert acc;induction first;intro acc;cbn[app W.gather];[reflexivity|apply IHfirst]. Qed.
Inductive Recorded core fe pcs stride t0:M.State->list D.State->SourceIOEffects.Trace->list W.Reply->M.State->list D.State->Prop:=
 |refl:forall s debts,Recorded core fe pcs stride t0 s debts[][]s debts
 |more:forall s mid out debts next final action events after values,L.Aligned s debts->
   M.step core fe pcs stride t0 action s=Some(mid,events)->L.Transition stride action s debts next->
   Recorded core fe pcs stride t0 mid next after values out final->
   Recorded core fe pcs stride t0 s debts(events++after)(listed(reply action s debts)++values)out final.
Theorem replay core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 forall debts,L.Aligned s debts->exists final values,Recorded core fe pcs stride t0 s debts events values out final /\ L.Aligned out final.
Proof.
 intro Run;induction Run;intros debts All;[exists debts,[];split;[constructor|exact All]|].
 destruct(L.step _ _ _ _ _ _ _ _ _ _ All H)as[next[Next AlignedNext]].
 destruct(IHRun next AlignedNext)as[final[values[Rest AlignedFinal]]].
 exists final,(listed(reply action s debts)++values);split;[eapply more;eassumption|exact AlignedFinal].
Qed.
Theorem gathered core fe pcs stride t0 s debts events values out final:
 Recorded core fe pcs stride t0 s debts events values out final->M.waited out=W.gather values(M.waited s).
Proof.
 intro Run;induction Run;[reflexivity|rewrite IHRun,gather_app,(step _ _ _ _ _ _ _ _ _ _ H H0);reflexivity].
Qed.
Theorem completed core fe pcs stride t0 count n events out rep result:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->M.finish pcs out=Some(rep,result)->
 exists final values started ended,
 Recorded core fe pcs stride t0(M.initial stride count n)(repeat D.initial count)events values out final /\
 L.Aligned out final /\ T.phase(M.timed out)=T.Ended started ended /\
 rep=SourcePoolWaitIO.report count started ended(W.gather values W.initial) /\
 result=SourcePoolWaitIO.verdict pcs(W.gather values W.initial).
Proof.
 intros Run Finish;destruct(replay _ _ _ _ _ _ _ _ Run _ (L.initial stride count n))as[final[values[History Good]]].
 pose proof(gathered _ _ _ _ _ _ _ _ _ _ _ History)as Collected.
 pose proof(SourcePoolMonitoredSize.workers _ _ _ _ _ _ _ _ _ Run)as Size.
 unfold M.finish in Finish;destruct(T.phase(M.timed out))as[|started|started ended]eqn:Phase;try discriminate.
 rewrite Collected,Size in Finish;injection Finish;intros Result Report.
 exists final,values,started,ended;split;[exact History|split;[exact Good|split;[reflexivity|split;[symmetry;exact Report|symmetry;exact Result]]]].
Qed.
End SourcePoolDeferredReport.
Print Assumptions SourcePoolDeferredReport.completed.
