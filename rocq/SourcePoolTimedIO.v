(** Interpret a finite scheduling choice sequence with real typed clock
    effects. Clock values are obtained from IO replies, never supplied by
    the scheduling choices. None denotes an invalid/incomplete schedule,
    not a runtime checker verdict. This is the progress-disabled lane. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedProjection SourcePoolTimedInvariant
 SourceDiagnosticExecutable SourceDiagnosticCheckFold CachedScheduledChecks SourceIOEffects SourceIOTraceFacts
 SourceIOControl SourceIORequestFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourcePoolTimedIO.
Module T:=SourcePoolTimedTasks.
Inductive Choice:=Start|Spawn|Wait|Advance(w:nat)|BeforeCheck(w:nat)|AfterCheck(w:nat)|End.
Definition clocked choice:=match choice with Start|BeforeCheck _|AfterCheck _|End=>true|_=>false end.
Definition action choice now:=match choice with
 |Start=>T.Start now|Spawn=>T.Spawn|Wait=>T.Wait|Advance w=>T.Advance w
 |BeforeCheck w=>T.BeforeCheck w now|AfterCheck w=>T.AfterCheck w now|End=>T.End now end.
Fixpoint execute core fe pcs choices s:Program(option T.State):=match choices with
 |[]=>Return(Some s)
 |choice::rest=>let next now:=match T.step core fe pcs(action choice now)s with
   |None=>Return None|Some out=>execute core fe pcs rest out end in
   if clocked choice then bind(request MonoNanos)next else next 0 end.
Lemma events choice now:T.events(action choice now)=
 if clocked choice then[Response MonoNanos(inr now)]else[].
Proof. destruct choice;reflexivity. Qed.
Theorem observed core fe pcs choices:forall s trace out,
 Runs(execute core fe pcs choices s)trace(Normal(Some out))->T.Runs core fe pcs s trace out.
Proof.
 induction choices as[|choice rest IH];intros s trace out Run;cbn[execute]in Run.
 - inversion Run;subst;constructor.
 - destruct(clocked choice)eqn:Clock.
   + destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Run)
     as[now[after[Events[Good Next]]]].
     destruct(T.step core fe pcs(action choice now)s)as[mid|]eqn:Step;[|inversion Next].
     rewrite Events;replace(Response MonoNanos(inr now)::after)with(T.events(action choice now)++after)
       by(rewrite events,Clock;reflexivity).
     eapply T.more;[exact Step|apply IH;exact Next].
   + destruct(T.step core fe pcs(action choice 0)s)as[mid|]eqn:Step;[|inversion Run].
     replace trace with(T.events(action choice 0)++trace)by(rewrite events,Clock;reflexivity).
     eapply T.more;[exact Step|apply IH;exact Run].
Qed.
Theorem no_exit core fe pcs choices:forall s,NoExit(execute core fe pcs choices s).
Proof.
 induction choices as[|choice rest IH];intro s;cbn[execute];[constructor|].
 destruct(clocked choice).
 - apply no_exit_bind;[apply(no_exit_request NatKind)|intro now].
   destruct(T.step core fe pcs(action choice now)s);[apply IH|constructor].
 - destruct(T.step core fe pcs(action choice 0)s);[apply IH|constructor].
Qed.
Definition check mode fe pcs jobs choices:=
 bind(execute(SourceDiagnosticExecutable.core mode)fe pcs choices
   (T.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs)))
 (fun result=>Return(match result with None=>None|Some out=>T.finish pcs out end)).
Theorem completed mode fe pcs jobs choices trace rep result:
 Runs(check mode fe pcs jobs choices)trace(Normal(Some(rep,result)))->
 exists out,T.Runs(SourceDiagnosticExecutable.core mode)fe pcs
   (T.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))trace out /\
 T.finish pcs out=Some(rep,result) /\
 result=SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs /\
 SourcePoolTimedCounts.SourcePoolTimedCounts.Balanced out.
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)
 as[returned[before[after[Events[Body Last]]]]].
 destruct returned as[out|];[|inversion Last].
 assert(Finished:T.finish pcs out=Some(rep,result))by(inversion Last;reflexivity).
 assert(Empty:after=[])by(inversion Last;reflexivity);subst after;rewrite app_nil_r in Events;subst trace.
 pose proof(observed _ _ _ _ _ _ _ Body)as Trace;exists out;split;[exact Trace|split;[exact Finished|split]].
 - exact(SourcePoolTimedProjection.exact mode fe pcs(CachedScheduledChecks.count jobs(length pcs))before out rep result
     (CachedScheduledChecks.positive jobs(length pcs))Trace Finished).
 - exact(SourcePoolTimedInvariant.initial_runs _ _ _ _ _ _ Trace).
Qed.
End SourcePoolTimedIO.
Print Assumptions SourcePoolTimedIO.observed.
Print Assumptions SourcePoolTimedIO.completed.
