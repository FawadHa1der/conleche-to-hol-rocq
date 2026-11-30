(** Literal workerLoop call order. A returned continuation bypasses
    nextReady once; a failed tryTake clears it. Timing is a carried
    payload, updated only by the actual installTimed result. *)
From ConLeche Require Import SourceSchedulerNextReadyControl.
Unset Implicit Arguments.
Module SourceSchedulerWorkerControl.
Inductive Phase:=Choose|NextReady(control:SourceSchedulerNextReadyControl.State)|Take(key:nat)|Install(key:nat)|Finished.
Section Timing.
Context(T:Type).
Record State:=mkState{stats:T;cont:option nat;lo:nat;hi:nat;phase:Phase}.
Inductive Event:=Selected|ReadyEvent(event:SourceSchedulerNextReadyControl.Event)|Taken(answer:bool)|Installed(next:option nat)(timing:T).
Definition after_ready timing control:=mkState timing None(SourceSchedulerNextReadyControl.lo control)(SourceSchedulerNextReadyControl.hi control)
 (match SourceSchedulerNextReadyControl.phase control with
 |SourceSchedulerNextReadyControl.Returned None=>Finished
 |SourceSchedulerNextReadyControl.Returned(Some key)=>Take key
 |_=>NextReady control end).
Definition advance n s event:option State:=match phase s,event with
 |Choose,Selected=>Some(mkState(stats s)(cont s)(lo s)(hi s)(match cont s with
   |Some key=>Take key|None=>NextReady(SourceSchedulerNextReadyControl.mkState(lo s)(hi s)SourceSchedulerNextReadyControl.Stop)end))
 |NextReady current,ReadyEvent next=>option_map(after_ready(stats s))(SourceSchedulerNextReadyControl.advance n current next)
 |Take key,Taken true=>Some(mkState(stats s)(cont s)(lo s)(hi s)(Install key))
 |Take _,Taken false=>Some(mkState(stats s)None(lo s)(hi s)Choose)
 |Install _,Installed next timing=>Some(mkState timing next(lo s)(hi s)Choose)
 |_,_=>None end.
Definition Aligned s:=match phase s with
 |NextReady control=>cont s=None /\ lo s=SourceSchedulerNextReadyControl.lo control /\ hi s=SourceSchedulerNextReadyControl.hi control
 |_=>True end.
Theorem after_ready_aligned timing control:Aligned(after_ready timing control).
Proof.
 unfold after_ready;destruct(SourceSchedulerNextReadyControl.phase control);try(repeat split;reflexivity).
 destruct answer;exact I.
Qed.
Theorem aligned n s event out:advance n s event=Some out->Aligned out.
Proof.
 unfold advance;destruct(phase s)as[|current|key|key|];destruct event as[|next|answer|next timing];try discriminate.
 - destruct(cont s);intro Run;injection Run as Equal;subst out;repeat split;reflexivity.
 - destruct(SourceSchedulerNextReadyControl.advance n current next)as[after|];cbn[option_map];try discriminate.
   intro Run;injection Run as Equal;subst out;apply after_ready_aligned.
 - destruct answer;intro Run;injection Run as Equal;subst out;exact I.
 - intro Run;injection Run as Equal;subst out;exact I.
Qed.
Theorem continuation n timing key low high:
 advance n(mkState timing(Some key)low high Choose)Selected=Some(mkState timing(Some key)low high(Take key)).
Proof. reflexivity. Qed.
Theorem no_continuation n timing low high:
 advance n(mkState timing None low high Choose)Selected=Some(after_ready timing(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)).
Proof. reflexivity. Qed.
Theorem failed n timing previous key low high:
 advance n(mkState timing previous low high(Take key))(Taken false)=Some(mkState timing None low high Choose).
Proof. reflexivity. Qed.
Theorem installed n timing previous key low high next final:
 advance n(mkState timing previous low high(Install key))(Installed next final)=Some(mkState final next low high Choose).
Proof. reflexivity. Qed.
Theorem terminal n timing previous low high event:advance n(mkState timing previous low high Finished)event=None.
Proof. destruct event;reflexivity. Qed.
Theorem ready_step n timing before event after:SourceSchedulerNextReadyControl.advance n before event=Some after->
 advance n(after_ready timing before)(ReadyEvent event)=Some(after_ready timing after).
Proof.
 intro Step;unfold advance,after_ready;cbn[phase stats].
 destruct(SourceSchedulerNextReadyControl.phase before)eqn:Phase;try(rewrite Step;reflexivity).
 unfold SourceSchedulerNextReadyControl.advance in Step;rewrite Phase in Step;destruct event;discriminate.
Qed.
End Timing.
End SourceSchedulerWorkerControl.
Print Assumptions SourceSchedulerWorkerControl.ready_step.
