(** Source-only draft: worker-loop PCs produce normal task results, then
    immutable task cells supply observations. One Round consists of the
    concrete source selection/claim/timed-install calls; those calls retain
    their own admitted interleavings. This is not a native task-table or
    arbitrary primitive-interleaving refinement. The existing installer
    relation covers its marking-free path: installed requires the stored
    noMark flag to be true. Return and lost-claim rounds admit either flag.
    IO-error production and worker
    termination remain separate obligations; no error-producing rule is
    fabricated here. Stored Except errors are nevertheless retained by the
    observation layer, rather than interpreted as IO throws. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelTaskEffects.
From ConLeche Require Import SourceParallelReadWorkerProgram.
From ConLeche Require Import SourceParallelReadWorkerSelection.
From ConLeche Require Import SourceParallelReadWorkerHistory.
From ConLeche Require Import SourceParallelReadTimingHistory.
From ConLeche Require Import SourceParallelReadCalls.
From ConLeche Require Import SourceParallelRuntimeControlledTiming.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceParallelRuntimeReadMachine.
From ConLeche Require Import SourceSchedulerWorkerControl.
From ConLeche Require Import SourceSchedulerWorkerTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerTaskStore.
Module O:=SourceParallelInstallTaskOrigins.
Module E:=SourceParallelTaskEffects.
Module W:=SourceParallelReadWorkerProgram.
Module Q:=SourceParallelReadWorkerSelection.
Module C:=SourceSchedulerWorkerControl.
Definition Value:=W.Value.
Definition Runtime:=SourceParallelCallerMachine.State Value.
Inductive PC:=Loop(timing:SourceStats.WStats)(cont:option nat)(low high:nat)
 |Returning(timing:SourceStats.WStats)(low high:nat).
Definition control pc:=match pc with
 |Loop timing cont low high=>C.mkState SourceStats.WStats timing cont low high C.Choose
 |Returning timing low high=>C.mkState SourceStats.WStats timing None low high C.Finished end.
(** owner is an abstract caller/scheduler actor assignment. It is neither
    the worker lane nor a proved native task/thread identity. *)
Inductive Cell:=Working(origin:O.Origin)(owner:nat)(pc:PC)
 |Completed(origin:O.Origin)(reply:E.Reply).
Definition Table:=nat->option Cell.
Definition put(table:Table)(key:nat)(value:Cell):Table:=
 fun other=>if Nat.eq_dec other key then Some value else table other.
Lemma put_same table key value:put table key value key=Some value.
Proof. unfold put;destruct(Nat.eq_dec key key);[reflexivity|contradiction]. Qed.
Lemma put_other table key value other:other<>key->put table key value other=table other.
Proof. intro Different;unfold put;destruct(Nat.eq_dec other key);[contradiction|reflexivity]. Qed.
Record State:=state{runtime:Runtime;tasks:Table}.
Definition empty common:=state common(fun _=>None).
Definition updated s key value common:=state common(put(tasks s)key value).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(origins:list O.Origin).
Inductive Round(owner lane:nat)(noMark:bool):PC->Runtime->list(C.Event SourceStats.WStats)->PC->Runtime->Prop:=
 |returning:forall timing cont low high before outLow outHigh after search,
 Q.Call Value ds hash base gate jobs owner cont low high before None outLow outHigh after search->
 Round owner lane noMark(Loop timing cont low high)before(Q.events cont search)
 (Returning timing outLow outHigh)after
 |lost:forall timing cont low high before key outLow outHigh selected search claimed,
 Q.Call Value ds hash base gate jobs owner cont low high before(Some key)outLow outHigh selected search->
 W.Claim mode fuel pins ds hash parts base gate jobs owner key selected claimed false->
 Round owner lane noMark(Loop timing cont low high)before
 (Q.events cont search++[C.Taken SourceStats.WStats false])
 (Loop timing None outLow outHigh)claimed
 |installed:forall timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next,
 noMark=true->
 Q.Call Value ds hash base gate jobs owner cont low high before(Some key)outLow outHigh selected search->
 W.Claim mode fuel pins ds hash parts base gate jobs owner key selected claimed true->
 SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs owner lane key claimed timing completed nextTiming packet next->
 Round owner lane noMark(Loop timing cont low high)before
 (Q.events cont search++[C.Taken SourceStats.WStats true;C.Installed SourceStats.WStats next nextTiming])
 (Loop nextTiming next outLow outHigh)completed.
Theorem round_actual owner lane noMark pc before events next after:
 Round owner lane noMark pc before events next after->forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;destruct Run as[
 timing cont low high before outLow outHigh after search Select|
 timing cont low high before key outLow outHigh selected search claimed Select Claim|
 timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next NoMark Select Claim Timed];intros stride programs prefix Prefix.
 - exact(Q.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select).
 - destruct(Q.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select)as[first First].
   destruct(SourceParallelReadWorkerHistory.claim_actual mode fuel pins ds hash parts base gate jobs owner key selected claimed false Claim)as[second Second].
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second).
 - destruct(Q.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select)as[first First].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as[selectedPrefix SelectedPrefix].
   destruct(SourceParallelReadWorkerHistory.claim_actual mode fuel pins ds hash parts base gate jobs owner key selected claimed true Claim)as[second Second].
   destruct(SourceParallelReadTimingHistory.actual mode fuel pins ds hash parts base gate jobs owner lane key stride programs selectedPrefix selected claimed timing completed nextTiming packet next SelectedPrefix(proj1 Claim)Timed)as[third Third].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as[taken Taken].
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Taken _ _ Third).
Qed.
Theorem round_control owner lane noMark pc before events next after:
 Round owner lane noMark pc before events next after->forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)(control pc)events(control next).
Proof.
 intro Run;destruct Run as[
 timing cont low high before outLow outHigh after search Select|
 timing cont low high before key outLow outHigh selected search claimed Select Claim|
 timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next NoMark Select Claim Timed];intros stride programs prefix Prefix.
 - pose proof(Q.control Value ds hash base gate jobs owner mode fuel pins parts stride programs prefix _ _ _ _ _ _ _ _ _ timing Prefix Select)as Chosen.
   inversion Select;subst;exact Chosen.
 - pose proof(Q.control Value ds hash base gate jobs owner mode fuel pins parts stride programs prefix _ _ _ _ _ _ _ _ _ timing Prefix Select)as Chosen.
   eapply SourceSchedulerWorkerTrace.append;[exact Chosen|].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|constructor].
 - pose proof(Q.control Value ds hash base gate jobs owner mode fuel pins parts stride programs prefix _ _ _ _ _ _ _ _ _ timing Prefix Select)as Chosen.
   eapply SourceSchedulerWorkerTrace.append;[exact Chosen|].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|constructor].
Qed.
Inductive Event:=Created(handle owner lane:nat)|Advanced(handle:nat)(events:list(C.Event SourceStats.WStats))
 |Published(handle:nat)(timing:SourceStats.WStats).
Inductive Step:State->Event->State->Prop:=
 |create:forall s handle owner lane marking,
 In(O.origin handle O.Dedicated(O.worker sharedId marking lane))origins->tasks s handle=None->
 Step s(Created handle owner lane)
 (updated s handle(Working(O.origin handle O.Dedicated(O.worker sharedId marking lane))owner
   (Loop SourceStats.empty None 0 0))(runtime s))
 |advance:forall s handle origin owner pc events next common,
 tasks s handle=Some(Working origin owner pc)->
 Round owner(O.lane(O.code origin))(O.noMark(O.code origin))pc(runtime s)events next common->
 Step s(Advanced handle events)(updated s handle(Working origin owner next)common)
 |publish:forall s handle origin owner timing low high,
 tasks s handle=Some(Working origin owner(Returning timing low high))->
 Step s(Published handle timing)(updated s handle(Completed origin(inr timing))(runtime s)).
Inductive Runs:State->list Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event middle events after,Step s event middle->Runs middle events after->Runs s(event::events)after.
Lemma pending_other (table:Table) key origin reply target:
 table key=Some(Completed origin reply)->
 (table target=None \/ exists birth owner pc,table target=Some(Working birth owner pc))->key<>target.
Proof. intros Stored Pending Same;subst target;destruct Pending as[Absent|[birth[owner[pc Busy]]]];congruence. Qed.
Theorem completed_step before event after key origin reply:
 Step before event after->tasks before key=Some(Completed origin reply)->
 tasks after key=Some(Completed origin reply).
Proof.
 intro Run;destruct Run as[s handle owner lane marking Allowed Absent|
 s handle birth owner pc events next common At RoundRun|
 s handle birth owner timing low high At];intro Stored;cbn[tasks updated].
 - rewrite put_other;[exact Stored|eapply pending_other;[exact Stored|left;exact Absent]].
 - rewrite put_other;[exact Stored|eapply pending_other;[exact Stored|right;eexists;eexists;eexists;exact At]].
 - rewrite put_other;[exact Stored|eapply pending_other;[exact Stored|right;eexists;eexists;eexists;exact At]].
Qed.
Theorem completed_history before events after key origin reply:
 Runs before events after->tasks before key=Some(Completed origin reply)->
 tasks after key=Some(Completed origin reply).
Proof. intro Run;induction Run;intro Stored;[exact Stored|apply IHRun;eapply completed_step;eassumption]. Qed.
Theorem published_reply s handle origin owner timing low high:
 tasks s handle=Some(Working origin owner(Returning timing low high))->exists after,
 Step s(Published handle timing)after /\ tasks after handle=Some(Completed origin(inr timing)).
Proof.
 intro At;exists(updated s handle(Completed origin(inr timing))(runtime s));split.
 - eapply publish;exact At.
 - cbn[tasks updated];apply put_same.
Qed.
Theorem published_requires_return before handle timing after:
 Step before(Published handle timing)after->exists origin owner low high,
 tasks before handle=Some(Working origin owner(Returning timing low high)) /\
 after=updated before handle(Completed origin(inr timing))(runtime before).
Proof.
 intro Run;inversion Run;subst;eexists;eexists;eexists;eexists;split;[eassumption|reflexivity].
Qed.
Theorem no_round_after_return owner lane noMark timing low high before events pc after:
 ~Round owner lane noMark(Returning timing low high)before events pc after.
Proof. intro Run;inversion Run. Qed.
Theorem normal_return_gate s origin owner timing cont low high events common final outLow outHigh:
 Round owner(O.lane(O.code origin))(O.noMark(O.code origin))(Loop timing cont low high)(runtime s)events(Returning final outLow outHigh)common->
 final=timing /\ exists search,
 Q.Call Value ds hash base gate jobs owner cont low high(runtime s)None outLow outHigh common search /\ events=Q.events cont search.
Proof. intro Run;inversion Run;subst;split;[reflexivity|eexists;split;[eassumption|reflexivity]]. Qed.
Theorem step_actual before event after:Step before event after->forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix(runtime before)->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs(runtime before)visits(runtime after).
Proof.
 intro Run;destruct Run as[s handle owner lane marking Allowed Absent|
 s handle birth owner pc events next common At Actual|
 s handle birth owner timing low high At];intros stride programs prefix Prefix;cbn[runtime updated].
 - exists[runtime s];constructor.
 - exact(round_actual owner(O.lane(O.code birth))(O.noMark(O.code birth))pc(runtime s)events next common Actual stride programs prefix Prefix).
 - exists[runtime s];constructor.
Qed.
Theorem history_actual before events after:Runs before events after->forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix(runtime before)->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs(runtime before)visits(runtime after).
Proof.
 intro Run;induction Run as[s|s event middle events after First Rest IH];intros stride programs prefix Prefix.
 - exists[runtime s];constructor.
 - destruct(step_actual s event middle First stride programs prefix Prefix)as[first FirstTrace].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ FirstTrace)as[joined Initialized].
   destruct(IH stride programs joined Initialized)as[last LastTrace].
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ FirstTrace _ _ LastTrace).
Qed.
End Program.
End SourceParallelWorkerTaskStore.
