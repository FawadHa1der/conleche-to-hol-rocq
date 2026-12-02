(** Literal deferred rep.set body and drain.set body, ParInstall.lean
    lines 1000-1002 and 1034-1046. Registration does not execute these
    programs. A report probes each handle and waits only on true replies;
    failed task results are omitted and selfStats is appended last.
    The drain waits on every handle, discarding both success and error. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import SourceStats SourceParallelTaskEffects.
Import ListNotations SourceParallelTaskEffects.
Unset Implicit Arguments.
Module SourceParallelTaskReport.
Definition add(stats:list SourceStats.WStats)(reply:Reply):=match reply with
 |inl _=>stats|inr worker=>stats++[worker]end.
Fixpoint scan(tasks:list nat)(running:nat)(stats:list SourceStats.WStats):Program(list SourceStats.WStats*nat):=
 match tasks with
 |[]=>Return(stats,running)
 |task::rest=>HasFinished task(fun finished=>if finished then
   Wait task(fun reply=>scan rest running(add stats reply))
   else scan rest(S running)stats)end.
Definition name running:=if running=?0 then SourceStats.text("install pool"%string)
 else SourceStats.text("install pool ("%string)++SourceStats.digits running++
 SourceStats.text(" still running, not counted)"%string).
Definition report jobs tStart tEnd tasks:Program(option SourceStats.PoolRep):=
 bind(scan tasks 0[])(fun '(stats,running)=>GetSelf(fun own=>Return(Some
 (SourceStats.mkPoolRep(name running)jobs(Some(SourceStats.text("the commit thread"%string)))tStart tEnd(stats++[own]))))).
Fixpoint drain(tasks:list nat):Program unit:=match tasks with
 |[]=>Return tt|task::rest=>Wait task(fun _=>drain rest)end.
Inductive Observation:=Running|Ended(reply:Reply).
Fixpoint events(observations:list(nat*Observation)):list Event:=match observations with
 |[]=>[]|(task,Running)::rest=>Finished task false::events rest
 |(task,Ended reply)::rest=>Finished task true::Waited task reply::events rest end.
Fixpoint workers(observations:list(nat*Observation)):list SourceStats.WStats:=match observations with
 |[]=>[]|(_,Ended(inr worker))::rest=>worker::workers rest|_::rest=>workers rest end.
Fixpoint pending(observations:list(nat*Observation)):nat:=match observations with
 |[]=>0|(_,Running)::rest=>S(pending rest)|_::rest=>pending rest end.
End SourceParallelTaskReport.
