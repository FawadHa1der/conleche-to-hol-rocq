(** Construct finite prefixes of the real recursive nextReady calls.
    Each retry uses entry facts proved for the preceding concrete call.
    A return or sleeping wait ends the prefix early. The iteration bound
    is proof bookkeeping, not a claimed source termination bound. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadNextReadyReturn SourceParallelReadNextReadyInitial
 SourceParallelReadNextReadyCycle SourceParallelRuntimeReadMachine SourceParallelReadCalls
 SourceParallelCallerMachine SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyIterations.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module C:=SourceParallelCallerMachine.
Module N:=SourceSchedulerNextReadyControl.
Module E:=SourceParallelReadNextReadyReturn.
Module Cycle:=SourceParallelReadNextReadyCycle.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Runs owner:nat->nat->nat->C.State T->C.State T->list N.Event->N.State->Prop:=
 |done:forall low high s,Runs owner 0 low high s s[](N.mkState low high N.Stop)
 |finished:forall budget low high before after events next,
  Cycle.Executed T ds hash base gate jobs owner low high before after events next->
  N.phase next<>N.Stop->Runs owner(S budget)low high before after events next
 |more:forall budget low high before middle first choice after last next,
  Cycle.Executed T ds hash base gate jobs owner low high before middle first choice->
  N.phase choice=N.Stop->Runs owner budget(N.lo choice)(N.hi choice)middle after last next->
  Runs owner(S budget)low high before after(first++last)next.
Theorem actual owner budget low high before after events next:
 Runs owner budget low high before after events next->exists visits,
 R.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run.
 - exists[s];constructor.
 - exact(Cycle.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H).
 - destruct(Cycle.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H)as[firstVisits First].
   destruct IHRun as[lastVisits Last];eapply Q.append;[exact First|exact Last].
Qed.
Theorem control owner budget low high before after events next:
 Runs owner budget low high before after events next->forall stride programs prefix,
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Stop)events next.
Proof.
 intro Run;induction Run;intros stride programs prefix Prefix.
 - constructor.
 - exact(Cycle.control T mode fuel pins ds hash parts base gate jobs stride programs prefix _ _ _ _ _ _ _ Prefix H).
 - destruct(Cycle.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H)as[visits Actual].
   destruct(Q.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)as[joined Initialized].
   pose proof(IHRun stride programs joined Initialized)as Tail.
   assert(Choice:choice=N.mkState(N.lo choice)(N.hi choice)N.Stop).
   { destruct choice;cbn[N.lo N.hi N.phase]in *;subst;reflexivity. }
   eapply SourceSchedulerNextReadyTrace.append.
   + exact(Cycle.control T mode fuel pins ds hash parts base gate jobs stride programs prefix _ _ _ _ _ _ _ Prefix H).
   + rewrite Choice;exact Tail.
Qed.
Theorem complete budget:forall stride programs prefix owner low high before,
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 E.Ready T owner low high before->exists after events next,Runs owner budget low high before after events next.
Proof.
 induction budget as[|budget IH];intros stride programs prefix owner low high before Prefix Ready.
 - exists before,[],(N.mkState low high N.Stop);constructor.
 - destruct(E.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before Prefix Ready)
    as[middle[first[choice[First Retry]]]].
   assert(Cases:N.phase choice=N.Stop \/ N.phase choice<>N.Stop).
   { destruct(N.phase choice);try(right;discriminate);left;reflexivity. }
   destruct Cases as[Again|Finished].
   + destruct(Cycle.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ First)as[visits Actual].
     destruct(Q.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)as[joined Initialized].
     destruct(IH stride programs joined owner(N.lo choice)(N.hi choice)middle Initialized(Retry Again))as[after[last[next Tail]]].
     exists after,(first++last),next;eapply more;[exact First|exact Again|exact Tail].
   + exists middle,first,choice;eapply finished;[exact First|exact Finished].
Qed.
Theorem initialized budget stride programs owner:exists after events next,
 Runs owner budget 0 0(C.initial T ds hash base gate jobs stride programs)after events next.
Proof.
 eapply complete with(prefix:=[C.initial T ds hash base gate jobs stride programs]);[constructor|apply SourceParallelReadNextReadyInitial.ready].
Qed.
End Program.
End SourceParallelReadNextReadyIterations.
Print Assumptions SourceParallelReadNextReadyIterations.actual.
Print Assumptions SourceParallelReadNextReadyIterations.control.
Print Assumptions SourceParallelReadNextReadyIterations.initialized.
