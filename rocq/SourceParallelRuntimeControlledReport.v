(** Literal Live.report in the common runtime. Its actual read replies
    determine the summary and text; no summary certificate is an input. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeLiveControl SourceParallelRuntimeLiveControlHistory
 SourceLiveCommands SourceLiveCommandHistory SourceLiveCommandBind SourceLiveCommandReport
 SourceLiveProgramBounds SourceLiveReferenceWrites SourceLiveMachine SourcePoolLive.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledReport.
Definition count before:=length(SourceLiveReferenceWrites.current(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value
 (SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))).
Definition Call owner now label before after text:=SourceParallelRuntimeLiveControl.Call
 SourceParallelRuntimeMixedLive.Value owner(SourceParallelRuntimeMixedLive.report now(count before)label)
 before after(SourceParallelRuntimeMixedLive.Text text).
Theorem reads owner now label before after text:Call owner now label before after text->exists events summary,
 SourceLiveCommandReport.Reads now(count before)0 SourcePoolLive.empty events summary /\
 text=SourcePoolLive.render now(count before)label summary.
Proof.
 intro Call;destruct(SourceParallelRuntimeLiveControlHistory.returned SourceParallelRuntimeMixedLive.Value owner _ _ _ _ Call)as[events History].
 destruct(SourceLiveCommandBind.mapped(list nat)SourceParallelRuntimeMixedLive.Value
  (SourceLiveCommands.report now(count before)label)SourceParallelRuntimeMixedLive.Text events
  (SourceParallelRuntimeMixedLive.Text text)History)as[value[Source Equal]].
 injection Equal as Equal;subst value.
 destruct(SourceLiveCommandReport.report now(count before)label events text Source)as[summary[Read Render]].
 exists events,summary;split;assumption.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem actual now label before after text:Call owner now label before after text->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof. intro Call;exact(SourceParallelRuntimeLiveControl.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Call). Qed.
Theorem complete stride programs prefix before previous now label:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before)owner=
 SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 exists after text,Call owner now label before after text.
Proof.
 intros Prefix Previous.
 assert(Bound:SourceLiveProgramBounds.Bounded SourceParallelRuntimeMixedLive.Value(count before)
  (length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))
  (SourceParallelRuntimeMixedLive.report now(count before)label)).
 { unfold SourceParallelRuntimeMixedLive.report,SourceParallelRuntimeMixedLive.embed.
   apply SourceLiveProgramBounds.bind;[apply SourceLiveProgramBounds.report|intro value;exact I]. }
 destruct(SourceParallelRuntimeLiveControl.initialized SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner stride programs prefix before _ previous Prefix Previous Bound)as(after & value & Call).
 destruct(SourceParallelRuntimeLiveControlHistory.returned SourceParallelRuntimeMixedLive.Value owner _ _ _ _ Call)as[events History].
 destruct(SourceLiveCommandBind.mapped(list nat)SourceParallelRuntimeMixedLive.Value
  (SourceLiveCommands.report now(count before)label)SourceParallelRuntimeMixedLive.Text events value History)as[text[Source Equal]];subst value.
 exists after,text;exact Call.
Qed.
End Program.
End SourceParallelRuntimeControlledReport.
Print Assumptions SourceParallelRuntimeControlledReport.reads.
Print Assumptions SourceParallelRuntimeControlledReport.complete.
