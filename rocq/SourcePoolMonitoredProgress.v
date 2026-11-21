(** Successful stderr writes in the integrated pool carry strictly
    increasing completed counts. Failed writes do not publish a count,
    and later workers may legitimately skip those counter values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolProgressCounter
 SourcePoolProgressInvariant SourcePoolMonitoredCounter SourcePoolGateInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredProgress.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolProgressCounter.
Module G:=SourcePoolGateInvariant.
Definition published action s:=match action with M.PutLine w None=>
 match nth_error(M.gates s)w with Some(M.Put _ n _)=>Some n|_=>None end|_=>None end.
Lemma acquire_last w s out event:C.step(C.Acquire w)s=Some(out,event)->C.lastLine out=C.lastLine s.
Proof. unfold C.step;destruct(C.phase s);intro Run;inversion Run;reflexivity. Qed.
Lemma release_last w s out event:C.step(C.Release w)s=Some(out,event)->C.lastLine out=C.lastLine s.
Proof.
 unfold C.step;destruct(C.phase s);try discriminate;destruct(w=?w0);intro Run;inversion Run;reflexivity.
Qed.
Lemma write_last s w k n line out event:G.Good s->nth_error(M.gates s)w=Some(M.Put k n line)->
 C.step(C.Write w)(M.counter s)=Some(out,event)->C.lastLine out=n.
Proof.
 intros Good Get Run;pose proof(Good w(M.Put k n line)Get)as Phase;cbn[G.Demand]in Phase.
 unfold C.step in Run;rewrite Phase,Nat.eqb_refl in Run;inversion Run;reflexivity.
Qed.
Theorem step_last core fe pcs stride t0 action s out events:G.Good s->
 M.step core fe pcs stride t0 action s=Some(out,events)->
 C.lastLine(M.counter out)=match published action s with None=>C.lastLine(M.counter s)|Some n=>n end.
Proof.
 intros Good Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:unfold published.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.counter];try reflexivity.
 all:try solve[match goal with A:C.step(C.Acquire ?w)?before=Some(?locked,?e),
 B:C.step(C.Bump ?w)?locked=Some(?counted,C.Completed ?who ?n)|-_=>
 rewrite(SourcePoolProgressInvariant.step_last _ _ _ _ B);exact(acquire_last w before locked e A)end].
 all:try solve[match goal with H:C.step(C.Release ?w)?before=Some(?after,?event)|-_=>exact(release_last w before after event H)end].
 all:try solve[eapply write_last;[exact Good|eassumption|eassumption]].
Qed.
Theorem increases action s n:G.Good s->C.Good(M.counter s)->published action s=Some n->C.lastLine(M.counter s)<n.
Proof.
 intros Good Counter;unfold published;destruct action;try discriminate;destruct error;try discriminate.
 destruct(nth_error(M.gates s)w)as[gate|]eqn:Get;[destruct gate|];try discriminate.
 intro Equal;injection Equal;intro;subst n.
 exact(proj2(proj2(G.put_count s w k n0 line Good Counter Get))).
Qed.
Fixpoint Increasing previous values:=match values with []=>True|n::rest=>previous<n /\ Increasing n rest end.
Definition listed(value:option nat):list nat:=match value with None=>[]|Some n=>[n]end.
Inductive Recorded core fe pcs stride t0:M.State->SourceIOEffects.SourceIOEffects.Trace->list nat->M.State->Prop:=
 |refl:forall s,Recorded core fe pcs stride t0 s[][]s
 |more:forall s mid out action events after values,M.step core fe pcs stride t0 action s=Some(mid,events)->
   Recorded core fe pcs stride t0 mid after values out->
   Recorded core fe pcs stride t0 s(events++after)(listed(published action s)++values)out.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 G.Good s->C.Good(M.counter s)->exists values,Recorded core fe pcs stride t0 s events values out /\ Increasing(C.lastLine(M.counter s))values.
Proof.
 intro Run;induction Run;intros Gates Counter;[exists[];split;[constructor|exact Logic.I]|].
 pose proof(G.step _ _ _ _ _ _ _ _ _ Gates H)as GatesMid.
 destruct(SourcePoolMonitoredCounter.step _ _ _ _ _ _ _ _ _ H)as[history CountSteps].
 pose proof(proj1(SourcePoolProgressInvariant.runs _ _ _ CountSteps Counter))as CounterMid.
 destruct(IHRun GatesMid CounterMid)as[values[RecordedAfter Ordered]].
 exists(listed(published action s)++values);split;[eapply more;eassumption|].
 pose proof(step_last _ _ _ _ _ _ _ _ _ Gates H)as Last.
 destruct(published action s)as[n|]eqn:Published;cbn[listed app Increasing];rewrite Last in Ordered;[split|exact Ordered].
 - exact(increases action s n Gates Counter Published).
 - exact Ordered.
Qed.
Theorem initial_runs core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->
 exists values,Recorded core fe pcs stride t0(M.initial stride count n)events values out /\ Increasing 0 values.
Proof. intro Run;exact(runs _ _ _ _ _ _ _ _ Run(G.initial stride count n)SourcePoolProgressInvariant.initial). Qed.
End SourcePoolMonitoredProgress.
Print Assumptions SourcePoolMonitoredProgress.initial_runs.
