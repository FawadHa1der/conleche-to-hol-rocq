(** Every finite valid monitored-pool transition history can be replayed
    by scheduling choices and the very same typed external replies. The
    schedule records only operations and worker IDs, never reply values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredIO
 SourceIOEffects SourceIORequestFacts.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredReplay.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module I:=SourcePoolMonitoredIO.
Definition choice action:=match action with
 |M.StartTime _=>I.Start|M.Spawn=>I.Spawn|M.Advance w=>I.Advance w
 |M.BeforeCheck w _=>I.BeforeCheck w|M.AfterCheck w _=>I.AfterCheck w
 |M.BeginTime w=>I.BeginTime w|M.BeginCur w=>I.BeginCur w|M.Idle w=>I.Idle w|M.Acquire w=>I.Acquire w
 |M.HeartbeatTime w _=>I.HeartbeatTime w|M.LiveTime w _=>I.LiveTime w|M.ReadLive w=>I.ReadLive w
 |M.PutLine w _=>I.PutLine w|M.FlushLine w _=>I.FlushLine w|M.UnlockWorker w=>I.UnlockWorker w
 |M.Wait=>I.Wait|M.EndTime _=>I.End end.
Theorem selected core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->I.Selected(I.plan(choice action)s)events action.
Proof.
 destruct action;intro Step;unfold M.step in Step;destruct(T.phase(M.timed s))eqn:Phase;try discriminate.
 all:unfold M.pure,M.clock,option_map,M.put,M.flush in Step.
 all:cbn[choice I.plan].
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:try solve[constructor;exact Logic.I].
 all:try solve[constructor;reflexivity].
 all:destruct error;constructor;[reflexivity|exact Logic.I].
Qed.
Theorem observed instruction trace action:I.Selected instruction trace action->
 Runs(I.resolve instruction)trace(Normal(Some action)).
Proof.
 intro Select;destruct Select;cbn[I.resolve].
 - constructor.
 - replace[Response op(inr now)]with([Response op(inr now)]++[])by reflexivity.
   eapply bind_normal;[apply SourceIORequestFacts.normal_run;exact H|constructor].
 - constructor;[exact H|constructor].
Qed.
Theorem replay core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 exists choices,Runs(I.execute core fe pcs stride t0 choices s)events(Normal(Some out)).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[choices Rest];exists(choice action::choices);cbn[I.execute].
 eapply bind_normal;[apply observed;exact(selected _ _ _ _ _ _ _ _ _ H)|].
 cbn;rewrite H;exact Rest.
Qed.
End SourcePoolMonitoredReplay.
Print Assumptions SourcePoolMonitoredReplay.replay.
