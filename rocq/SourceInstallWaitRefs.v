(** The handshake's record and commitWait operations execute the checked
    reference protocols. The fast/sleep checks branch on the actual get
    reply, and publication/announcement/reset use swap, not a value oracle. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceInstallWaitProtocol SourceInstallRecordState SourceInstallRecordCalls
 SourceTypedRefProtocol SourceValueRefCalls.
Unset Implicit Arguments.
Module SourceInstallWaitRefs.
Module P:=SourceInstallWaitProtocol.
Module S:=SourceInstallRecordState.
Module R:=SourceInstallRecordCalls.
Module V:=SourceValueRefCalls.
Module T:=SourceTypedRefProtocol.
Section Payload.
Context(A:Type)(payload:A)(commitOwner installOwner recordIndex:nat).
Definition Ref:=T.State(S.RecordState A)bool.
Record State:=mkState{control:P.State;record:Ref;waiting:V.Ref nat}.
Definition recordValue(done:bool):=if done then S.Done A payload else S.Taken A.
Definition flag(active:bool):=if active then Datatypes.S recordIndex else 0.
Definition Ready s:=R.Ready A(recordValue(P.done(control s)))(record s) /\
 V.Ready nat(flag(P.announced(control s)))(waiting s).
Definition keep s next:=mkState next(record s)(waiting s).
Definition seen(q:option A):=match q with Some _=>true|None=>false end.
Definition readRecord s(asleep:bool):=match R.peek A commitOwner(record s)with
 |None=>None|Some(out,q)=>Some(mkState
   (P.next(control s)(if asleep then if seen q then P.Unlock else P.Wait
     else if seen q then P.Returned else P.Announce))out(waiting s))end.
Definition announce s value phase:=match V.set nat commitOwner(flag value)(waiting s)with
 |None=>None|Some(out)=>Some(mkState
   (P.mkState(P.done(control s))value(P.lock(control s))phase(P.installer(control s)))(record s)out)end.
Definition publish s:=match R.store A installOwner payload(record s)with
 |None=>None|Some out=>Some(mkState
   (P.mkState true(P.announced(control s))(P.lock(control s))(P.commit(control s))P.ReadWait)out(waiting s))end.
Definition readWaiting s:=match V.get nat installOwner(waiting s)with
 |None=>None|Some(out,value)=>Some(mkState
   (P.installNext(control s)(if value=?Datatypes.S recordIndex then P.AcquireSignal else P.Finished))(record s)out)end.
Definition tick side s:=match side with
 |P.Commit=>match P.commit(control s)with
   |P.Fast=>readRecord s false|P.Check=>readRecord s true
   |P.Announce=>announce s true P.Acquire|P.Reset=>announce s false P.Returned
   |_=>option_map(keep s)(P.tick side(control s))end
 |P.Installer=>match P.installer(control s)with
   |P.Publish=>publish s|P.ReadWait=>readWaiting s
   |_=>option_map(keep s)(P.tick side(control s))end
 |P.Spurious=>option_map(keep s)(P.tick side(control s))end.
Theorem read_record s asleep:Ready s->exists out,
 readRecord s asleep=Some out /\
 control out=P.next(control s)(if asleep then if P.done(control s)then P.Unlock else P.Wait
   else if P.done(control s)then P.Returned else P.Announce) /\ Ready out.
Proof.
 intros[Record Waiting];destruct(R.peek_complete A commitOwner(recordValue(P.done(control s)))(record s)Record)
 as[out[Read Valid]].
 unfold readRecord;rewrite Read.
 assert(Seen:seen(S.peek A(recordValue(P.done(control s))))=P.done(control s)).
 {unfold recordValue;destruct(P.done(control s));reflexivity. }
 rewrite Seen;eexists;split;[reflexivity|split;[reflexivity|split;[exact Valid|exact Waiting]]].
Qed.
Theorem announced s value phase:Ready s->exists out,
 announce s value phase=Some out /\ control out=
 P.mkState(P.done(control s))value(P.lock(control s))phase(P.installer(control s)) /\ Ready out.
Proof.
 intros[Record Waiting];destruct(V.set_complete nat commitOwner(flag value)(flag(P.announced(control s)))(waiting s)Waiting)
 as[out[Write Valid]];unfold announce;rewrite Write;eexists;split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.
Theorem published s:Ready s->exists out,publish s=Some out /\ control out=
 P.mkState true(P.announced(control s))(P.lock(control s))(P.commit(control s))P.ReadWait /\ Ready out.
Proof.
 intros[Record Waiting];destruct(R.store_complete A installOwner payload(recordValue(P.done(control s)))(record s)Record)
 as[out[Write Valid]];unfold publish;rewrite Write;eexists;split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.
Theorem read_waiting s:Ready s->exists out,readWaiting s=Some out /\ control out=
 P.installNext(control s)(if P.announced(control s)then P.AcquireSignal else P.Finished) /\ Ready out.
Proof.
 intros[Record Waiting];destruct(V.get_complete nat installOwner(flag(P.announced(control s)))(waiting s)Waiting)
 as[out[Read Valid]];unfold readWaiting;rewrite Read.
 assert(Flag:(flag(P.announced(control s))=?Datatypes.S recordIndex)=P.announced(control s)).
 {unfold flag;destruct(P.announced(control s));[apply Nat.eqb_refl|reflexivity]. }
 rewrite Flag;eexists;split;[reflexivity|split;[reflexivity|split;assumption]].
Qed.
End Payload.
End SourceInstallWaitRefs.
Print Assumptions SourceInstallWaitRefs.read_record.
Print Assumptions SourceInstallWaitRefs.published.
