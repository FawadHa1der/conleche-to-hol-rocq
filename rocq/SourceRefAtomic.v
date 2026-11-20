(** A computed, uninterrupted get/modify call completes in at most three
    primitive protocol steps after invocation. Its history is explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceRefProtocol SourceRefHistory SourceRefCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRefAtomic.
Module R:=SourceRefProtocol.
Module H:=SourceRefHistory.
Module C:=SourceRefCalls.
Fixpoint drive fuel w s:option(R.State*nat):=match fuel with
 |0=>None|S fuel=>match R.tick w s with None=>None|Some(out,event)=>
   match C.response event with Some result=>Some(out,result)|None=>drive fuel w out end end end.
Definition run w op s:=match H.invoke w op s with None=>None|Some start=>drive 3 w start end.
Theorem drive_history fuel w:forall s out result,drive fuel w s=Some(out,result)->
 exists events,H.Runs s events out.
Proof.
 induction fuel;intros s out result Run;[discriminate|].
 cbn[drive]in Run;destruct(R.tick w s)as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.response event)as[value|]eqn:Reply.
 - inversion Run;subst mid result;exists[event];eapply H.more;[eapply H.advance;exact Tick|constructor].
 - destruct(IHfuel mid out result Run)as[events Trace];exists(event::events);eapply H.more;[eapply H.advance;exact Tick|exact Trace].
Qed.
Theorem history w op s out result:run w op s=Some(out,result)->exists events,H.Runs s events out.
Proof.
 unfold run;destruct(H.invoke w op s)as[start|]eqn:Call;[|discriminate].
 intro Run;destruct(drive_history 3 w start out result Run)as[events Trace].
 exists(R.Silent::events);eapply H.more;[eapply H.call;exact Call|exact Trace].
Qed.
Theorem drive_result fuel w op value:forall s out result,R.Good value s->C.Active op(R.threads s w)->
 drive fuel w s=Some(out,result)->result=fst(C.answer op value) /\
 R.threads out w=R.Returned result /\ R.Good(snd(C.answer op value))out.
Proof.
 induction fuel;intros s out result Valid Active Run;[discriminate|].
 cbn[drive]in Run;destruct(R.tick w s)as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.step value s w op mid event Valid Active Tick)as[[Silent[Next GoodMid]]|[Reply[Returned GoodMid]]].
 - subst event;cbn[C.response]in Run;exact(IHfuel mid out result GoodMid Next Run).
 - subst event;rewrite C.reply_response in Run;inversion Run;subst mid result;split;[reflexivity|split;assumption].
Qed.
Theorem result w op value s out valueOut:R.Good value s->run w op s=Some(out,valueOut)->
 valueOut=fst(C.answer op value) /\ R.threads out w=R.Returned valueOut /\ R.Good(snd(C.answer op value))out.
Proof.
 intros Valid;unfold run;destruct(H.invoke w op s)as[start|]eqn:Call;[|discriminate].
 intro Run;eapply drive_result;[eapply H.invoke_valid;[exact Valid|exact Call]|eapply C.invoke_active;exact Call|exact Run].
Qed.
Theorem completes w op s value:R.cell s=Some value->
 (R.threads s w=R.Idle \/ exists v,R.threads s w=R.Returned v)->exists out result,run w op s=Some(out,result).
Proof.
 intros Cell Start;destruct s as[cell ts];cbn[R.cell]in Cell;subst cell;cbn[R.threads]in Start.
 destruct Start as[Idle|[v Returned]];destruct op;unfold run,H.invoke;
 cbn[SourceRefProtocol.threads];[rewrite Idle|rewrite Idle|rewrite Returned|rewrite Returned];
 cbv[H.waiting drive R.tick R.update R.cell R.threads R.replace SourceRefProtocol.update SourceRefProtocol.cell SourceRefProtocol.threads SourceRefProtocol.replace C.response];rewrite ?Nat.eqb_refl;
 cbv[H.waiting drive R.tick R.update R.cell R.threads R.replace SourceRefProtocol.update SourceRefProtocol.cell SourceRefProtocol.threads SourceRefProtocol.replace C.response];rewrite ?Nat.eqb_refl;
 cbv[H.waiting drive R.tick R.update R.cell R.threads R.replace SourceRefProtocol.update SourceRefProtocol.cell SourceRefProtocol.threads SourceRefProtocol.replace C.response];rewrite ?Nat.eqb_refl;
 cbv[H.waiting drive R.tick R.update R.cell R.threads R.replace SourceRefProtocol.update SourceRefProtocol.cell SourceRefProtocol.threads SourceRefProtocol.replace C.response];rewrite ?Nat.eqb_refl;
 eexists;eexists;reflexivity.
Qed.
End SourceRefAtomic.
Print Assumptions SourceRefAtomic.history.
Print Assumptions SourceRefAtomic.completes.
Print Assumptions SourceRefAtomic.result.
