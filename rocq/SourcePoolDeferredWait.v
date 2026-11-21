(** Actual ordered waits read the source-positioned committed statistics.
    A worker with a heartbeat debt cannot be joined successfully. A failed
    worker returns its IO error and contributes no statistics payload. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolDeferredStats SourcePoolStatsLedger
 SourcePoolStatsDelay SourcePoolStatsChanges SourcePoolWaitResults SourceDiagnosticPoolTasks.
Unset Implicit Arguments.
Module SourcePoolDeferredWait.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module L:=SourcePoolStatsLedger.
Module D:=SourcePoolStatsDelay.
Module S:=SourcePoolStatsChanges.
Module W:=SourcePoolWaitResults.
Definition payload worker debt:option W.Reply:=option_map(fun reply=>match reply with
 |inl error=>inl error|inr stats=>inr(M.Q.rows worker,stats)end)(D.receipt debt).
Definition reply s debts:=let w:=B.joined(T.tasks(M.timed s))in
 match nth_error(M.Q.workers(B.pool(T.tasks(M.timed s))))w,nth_error debts w with
 |Some worker,Some debt=>payload worker debt|_,_=>None end.
Theorem waited s out debts:SourcePoolDeferredStats.Aligned s debts->M.wait s=Some out->
 exists value,reply s debts=Some value /\ M.waited out=W.add(M.waited s)value.
Proof.
 intros All Run;unfold M.wait in Run;destruct(B.waiting(T.tasks(M.timed s)));[|discriminate].
 destruct(nth_error(M.gates s)(B.joined(T.tasks(M.timed s)) ))as[gate|]eqn:Gate;[|discriminate].
 destruct(nth_error(M.Q.workers(B.pool(T.tasks(M.timed s))))(B.joined(T.tasks(M.timed s))))as[worker|]eqn:Worker;[|destruct gate;discriminate].
 destruct(nth_error(T.locals(M.timed s))(B.joined(T.tasks(M.timed s))))as[local|]eqn:Local;[|destruct gate;discriminate].
 destruct gate;try discriminate.
 - destruct(B.wait(T.tasks(M.timed s)))as[next|];[|discriminate];injection Run;intro;subst out.
   destruct(L.at_gate _ _ _ All _ M.Ready Gate)as[st[debt[St[Debt Valid]]]].
   pose proof(S.map_lookup _ _ T.stats _ _ _ Local)as Get;fold(S.stats(M.timed s))in Get.
   assert(Receipt:D.receipt debt=Some(inr(T.stats local)))by(exact(L.returned _ _ _ _ _ _ All Gate Get Debt)).
   exists(inr(M.Q.rows worker,T.stats local));split;[unfold reply;rewrite Worker,Debt;unfold payload;rewrite Receipt;reflexivity|reflexivity].
 - injection Run;intro;subst out.
   destruct(L.at_gate _ _ _ All _ (M.Failed error)Gate)as[st[debt[St[Debt[Valid[Early Phase]]]]]].
   destruct Phase as[k[ts[te Phase]]].
   exists(inl error);split;[unfold reply;rewrite Worker,Debt;unfold payload;rewrite(D.failure_discards _ _ _ _ _ Phase);reflexivity|reflexivity].
Qed.
End SourcePoolDeferredWait.
Print Assumptions SourcePoolDeferredWait.waited.
