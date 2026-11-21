(** Statistics counts remain tied to the actual published checker rows,
    including progress interleavings and workers which later fail in IO.
    Failed task replies contribute neither rows nor statistics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolTimedCounts SourcePoolTimedInvariant
 SourceDiagnosticPoolTasks SourcePoolWaitResults SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredStats.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolTimedCounts.
Module B:=SourceDiagnosticPoolTasks.
Module W:=SourcePoolWaitResults.
Module S:=SourceStats.
Lemma wait_pool s out:B.wait s=Some out->B.pool out=B.pool s.
Proof.
 unfold B.wait;destruct(B.waiting s);[|discriminate].
 destruct(nth_error(M.Q.workers(B.pool s))(B.joined s))as[t|];[|discriminate].
 destruct(M.Q.done t);intro Run;inversion Run;reflexivity.
Qed.
Theorem step core fe pcs stride t0 action s out events:C.Balanced(M.timed s)->
 M.step core fe pcs stride t0 action s=Some(out,events)->C.Balanced(M.timed out).
Proof.
 intros Old Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.timed];try exact Old.
 all:try solve[match goal with H:T.step ?c ?f ?ps ?a ?before=Some ?after|-_=>
 exact(SourcePoolTimedInvariant.step c f ps a before after Old H)end].
 all:unfold C.Balanced;cbn[T.withTasks T.tasks T.locals B.pool];try exact Old.
 all:match goal with H:B.wait ?before=Some ?after|-_=>rewrite(wait_pool before after H);exact Old end.
Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 C.Balanced(M.timed s)->C.Balanced(M.timed out).
Proof. intro Run;induction Run;intro Valid;[exact Valid|apply IHRun;exact(step _ _ _ _ _ _ _ _ _ Valid H)]. Qed.
Theorem initial_runs core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->C.Balanced(M.timed out).
Proof. intro Run;exact(runs _ _ _ _ _ _ _ _ Run(SourcePoolTimedInvariant.initial count n)). Qed.
Definition total_stats stats:=fold_right(fun stat total=>S.n stat+total)0 stats.
Definition total_rows(groups:list W.Rows):=fold_right(fun rows total=>length rows+total)0 groups.
Definition Collected acc:=total_stats(W.stats acc)=total_rows(W.groups acc).
Theorem add_failure acc error:Collected acc->Collected(W.add acc(inl error)).
Proof. exact(fun H=>H). Qed.
Lemma total_stats_app left right:total_stats(left++right)=total_stats left+total_stats right.
Proof. induction left as[|a rest IH];[reflexivity|].
 change(S.n a+total_stats(rest++right)=(S.n a+total_stats rest)+total_stats right).
 rewrite IH;apply PeanoNat.Nat.add_assoc. Qed.
Theorem add_success acc rows stats:Collected acc->S.n stats=length rows->Collected(W.add acc(inr(rows,stats))).
Proof.
 intros Old Count;unfold Collected,W.add;cbn[W.stats W.groups].
 change(total_stats(W.stats acc++[stats])=length rows+total_rows(W.groups acc)).
 rewrite total_stats_app.
 change(total_stats(W.stats acc)+(S.n stats+0)=length rows+total_rows(W.groups acc)).
 unfold Collected in Old;rewrite PeanoNat.Nat.add_0_r,Old,Count;apply PeanoNat.Nat.add_comm.
Qed.
Theorem collected_step core fe pcs stride t0 action s out events:C.Balanced(M.timed s)->Collected(M.waited s)->
 M.step core fe pcs stride t0 action s=Some(out,events)->Collected(M.waited out).
Proof.
 intros Balanced Old Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.waited];try exact Old;try(apply add_failure;exact Old).
 all:apply add_success;[exact Old|eapply(C.at_pair _ _ C.Count _ _ Balanced);eassumption].
Qed.
Theorem collected_runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 C.Balanced(M.timed s)->Collected(M.waited s)->Collected(M.waited out).
Proof.
 intro Run;induction Run;intros Balanced Counts;[exact Counts|apply IHRun].
 - exact(step _ _ _ _ _ _ _ _ _ Balanced H).
 - exact(collected_step _ _ _ _ _ _ _ _ _ Balanced Counts H).
Qed.
Theorem initial_collected core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->Collected(M.waited out).
Proof. intro Run;exact(collected_runs _ _ _ _ _ _ _ _ Run(SourcePoolTimedInvariant.initial count n)eq_refl). Qed.
End SourcePoolMonitoredStats.
Print Assumptions SourcePoolMonitoredStats.initial_runs.
Print Assumptions SourcePoolMonitoredStats.initial_collected.
