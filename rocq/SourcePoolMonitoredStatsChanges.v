(** The integrated pool changes full worker statistics only at its actual
    publication step, using that worker's measured record and two clocks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolStatsChanges.
Unset Implicit Arguments.
Module SourcePoolMonitoredStatsChanges.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module S:=SourcePoolStatsChanges.
Definition result action s:=match action with M.Advance w=>
 match S.samples w(M.timed s)with Some sample=>S.change w sample(M.timed s)|None=>S.stats(M.timed s)end
 |_=>S.stats(M.timed s)end.
Lemma advance core fe pcs w s out:T.step core fe pcs(T.Advance w)s=Some out->
 S.stats out=match S.samples w s with Some sample=>S.change w sample s|None=>S.stats s end.
Proof. unfold T.step;destruct(T.phase s);try discriminate;apply S.advance. Qed.
Theorem step core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->S.stats(M.timed out)=result action s.
Proof.
 intro Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:unfold result.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.timed];try reflexivity.
 all:first[match goal with H:T.step ?c ?f ?ps(T.Advance ?w)?before=Some ?after|-_=>
   exact(advance c f ps w before after H)end|
   match goal with H:T.step ?c ?f ?ps ?a ?before=Some ?after|-_=>
   exact(S.other c f ps a before after ltac:(intros j Bad;discriminate)H)end].
Qed.
End SourcePoolMonitoredStatsChanges.
Print Assumptions SourcePoolMonitoredStatsChanges.step.
