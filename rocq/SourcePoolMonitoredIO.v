(** Execute monitored-pool scheduling choices using typed external replies.
    Choices contain neither clock values nor invented IO failures. Output
    failures become the worker's pending exception, so its release action
    runs before the ordered wait observes failure. None marks a blocked or
    incomplete schedule; it is never a checker acceptance result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourceIOEffects
 SourceIOTraceFacts SourceIOControl SourceIORequestFacts SourceProcessEffects.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourcePoolMonitoredIO.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Inductive Choice:=Start|Spawn|Advance(w:nat)|BeforeCheck(w:nat)|AfterCheck(w:nat)
 |BeginTime(w:nat)|BeginCur(w:nat)|Idle(w:nat)|Acquire(w:nat)|HeartbeatTime(w:nat)|LiveTime(w:nat)
 |ReadLive(w:nat)|PutLine(w:nat)|FlushLine(w:nat)|UnlockWorker(w:nat)|Wait|End.
Inductive Instruction:=Silent(action:M.Action)|Clock(op:Op NatKind)(next:nat->M.Action)
 |Output(op:Op UnitKind)(next:option Text->M.Action)|Invalid.
Definition error(reply:Reply UnitKind):option Text:=match reply with inl e=>Some e|inr _=>None end.
Definition plan choice s:=match choice with
 |Start=>Clock MonoNanos M.StartTime|Spawn=>Silent M.Spawn|Advance w=>Silent(M.Advance w)
 |BeforeCheck w=>Clock MonoNanos(M.BeforeCheck w)|AfterCheck w=>Clock MonoNanos(M.AfterCheck w)
 |BeginTime w=>Silent(M.BeginTime w)|BeginCur w=>Silent(M.BeginCur w)|Idle w=>Silent(M.Idle w)
 |Acquire w=>Silent(M.Acquire w)|HeartbeatTime w=>Clock MonoMs(M.HeartbeatTime w)
 |LiveTime w=>Clock MonoNanos(M.LiveTime w)|ReadLive w=>Silent(M.ReadLive w)
 |PutLine w=>match nth_error(M.gates s)w with
   |Some(M.Put _ _ line)=>Output(UnitOp(SourceProcessEffects.WriteStderr line))(M.PutLine w)
   |_=>Invalid end
 |FlushLine w=>match nth_error(M.gates s)w with
   |Some(M.Flush _ _)=>Output(UnitOp SourceProcessEffects.FlushStderr)(M.FlushLine w)
   |_=>Invalid end
 |UnlockWorker w=>Silent(M.UnlockWorker w)|Wait=>Silent M.Wait|End=>Clock MonoNanos M.EndTime end.
Definition resolve instruction:Program(option M.Action):=match instruction with
 |Silent action=>Return(Some action)
 |Clock op next=>bind(request op)(fun now=>Return(Some(next now)))
 |Output op next=>Call op(fun reply=>Return(Some(next(error reply))))
 |Invalid=>Return None end.
Inductive Selected:Instruction->Trace->M.Action->Prop:=
 |silent:forall action,Selected(Silent action)[]action
 |clock:forall op next now,success op now->Selected(Clock op next)[Response op(inr now)](next now)
 |output:forall op next reply,GoodReply op reply->Selected(Output op next)[Response op reply](next(error reply)).
Theorem resolved instruction trace action:Runs(resolve instruction)trace(Normal(Some action))->
 Selected instruction trace action.
Proof.
 destruct instruction;cbn[resolve];intro Run.
 - inversion Run;subst;constructor.
 - destruct(SourceIORequestFacts.bind_normal_inv _ NatKind op _ _ _ Run)
   as[now[after[Events[Good Next]]]];inversion Next;subst;constructor;exact Good.
 - destruct(call_inv _ _ _ _ _ _ Run)as[reply[after[Events[Good Next]]]];
   inversion Next;subst;constructor;exact Good.
 - inversion Run.
Qed.
Theorem event_agrees core fe pcs stride t0 choice s trace action out events:
 Selected(plan choice s)trace action->M.step core fe pcs stride t0 action s=Some(out,events)->events=trace.
Proof.
 destruct choice;cbn[plan];intros Select Step.
 all:repeat match goal with H:Selected(match ?x with _=>_ end)_ _|-_=>destruct x eqn:? end.
 all:try solve[inversion Select].
 all:inversion Select;subst;clear Select;unfold M.step in Step;destruct(T.phase(M.timed s))eqn:Phase;try discriminate.
 all:unfold M.pure,M.clock,option_map,M.put,M.flush in Step.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>
   destruct x eqn:?;cbn[M.pure M.clock option_map]in H end;try discriminate.
 all:try solve[inversion Step;reflexivity].
all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:destruct reply as[err|[]];cbn[error]in *;try discriminate;
   repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end;reflexivity.
Qed.
Fixpoint execute core fe pcs stride t0 choices s:Program(option M.State):=match choices with
 |[]=>Return(Some s)
 |choice::rest=>bind(resolve(plan choice s))(fun selected=>match selected with
   |None=>Return None|Some action=>match M.step core fe pcs stride t0 action s with
     |None=>Return None|Some(out,_)=>execute core fe pcs stride t0 rest out end end)end.
Theorem observed core fe pcs stride t0 choices:forall s trace out,
 Runs(execute core fe pcs stride t0 choices s)trace(Normal(Some out))->
 M.Runs core fe pcs stride t0 s trace out.
Proof.
 induction choices as[|choice rest IH];intros s trace out Run;cbn[execute]in Run.
 - inversion Run;subst;constructor.
 - destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)
   as[selected[before[after[Events[First Last]]]]].
   destruct selected as[action|];[|inversion Last].
   destruct(M.step core fe pcs stride t0 action s)as[[mid emitted]|]eqn:Step;[|inversion Last].
   pose proof(event_agrees core fe pcs stride t0 choice s before action mid emitted
     (resolved _ _ _ First)Step)as Equal;subst emitted;rewrite Events.
   eapply M.more;[exact Step|apply IH;exact Last].
Qed.
Theorem no_exit core fe pcs stride t0 choices:forall s,NoExit(execute core fe pcs stride t0 choices s).
Proof.
 induction choices as[|choice rest IH];intro s;cbn[execute];[constructor|].
 apply no_exit_bind.
 - destruct(plan choice s);cbn[resolve];try constructor.
   + apply no_exit_bind;[apply(no_exit_request NatKind)|intro;constructor].
   + intro;constructor.
 - intros[action|];[|constructor].
   destruct(M.step core fe pcs stride t0 action s)as[[mid emitted]|];[apply IH|constructor].
Qed.
End SourcePoolMonitoredIO.
Print Assumptions SourcePoolMonitoredIO.observed.
Print Assumptions SourcePoolMonitoredIO.no_exit.
