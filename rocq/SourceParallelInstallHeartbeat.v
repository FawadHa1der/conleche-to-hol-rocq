(** Commit-loop heartbeat: millisecond time, Live.report's nanosecond
    time and actual reference reads, exact line, write and flush. IO
    failures retain the report's reference effects and its emitted prefix.
    The enclosing commit/cleanup interpreter must place this call. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax SourceLiveReferenceReport SourceLiveReferenceWrites
 SourceSerialHeartbeat SourceDriverText ScanTypes ScanDecimalRender SourceIOEffects SourceProcessEffects SourceIOTraceFacts.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelInstallHeartbeat.
Module H:=SourceSerialHeartbeat.
Module W:=SourceLiveReferenceWrites.
Definition label ds key:=match nth_error ds key with
 |Some d=>SourceDriverText.label d
 |None=>ScanTypes.bytes("record "%string)++ScanDecimalRender.digits key end.
Definition line position total d now t0 extra:=ScanTypes.bytes("con-leche: install "%string)++
 ScanDecimalRender.digits position++ScanTypes.bytes("/"%string)++ScanDecimalRender.digits total++
 ScanTypes.bytes(" "%string)++SourceDriverText.label d++ScanTypes.bytes(" t="%string)++
 SourceDriverText.msSecs(now-t0)++ScanTypes.bytes("s"%string)++extra++[10].
Definition Call ds stride position total d t0 who before trace after result:=
 if H.due stride position then exists ms ns extra emitted,
 SourceLiveReferenceReport.Call who ns(label ds)before after extra /\
 Runs(H.writeFlush(line position total d ms t0 extra))emitted result /\
 trace=Response MonoMs(inr ms)::Response MonoNanos(inr ns)::emitted
 else after=before /\ trace=[] /\ result=Normal tt.
Lemma write_normal text:
 Runs(H.writeFlush text)
 [Response(UnitOp(SourceProcessEffects.WriteStderr text))(inr tt);
  Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)](Normal tt).
Proof.
 unfold H.writeFlush.
 eapply bind_normal with(before:=[Response(UnitOp(SourceProcessEffects.WriteStderr text))(inr tt)])(value:=tt).
 - constructor;[exact I|constructor].
 - constructor;[exact I|constructor].
Qed.
Theorem complete ds stride position total d t0 who before values(ms ns:nat):
 W.Model values before->W.Ready who before->exists trace after,
 Call ds stride position total d t0 who before trace after(Normal tt) /\
 (exists values,W.Model values after) /\ W.Ready who after.
Proof.
 intros Model Ready;unfold Call;destruct(H.due stride position).
 - destruct(SourceLiveReferenceReport.callable who ns(label ds)before values Model Ready)
   as[after[extra[Report[After Available]]]].
   exists[Response MonoMs(inr ms);Response MonoNanos(inr ns);
    Response(UnitOp(SourceProcessEffects.WriteStderr(line position total d ms t0 extra)))(inr tt);
    Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)],after.
   split.
   + exists ms,ns,extra,[Response(UnitOp(SourceProcessEffects.WriteStderr(line position total d ms t0 extra)))(inr tt);
      Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)].
     split;[exact Report|split;[apply write_normal|reflexivity]].
   + split;assumption.
 - exists[],before;split;[repeat split;reflexivity|split;[exists values;exact Model|exact Ready]].
Qed.
Theorem no_exit ds stride position total d t0 who before trace after code:
 ~Call ds stride position total d t0 who before trace after(Halted code).
Proof.
 unfold Call;destruct(H.due stride position).
 - intros(ms & ns & extra & emitted & Report & Output & Events).
   exact(SourceIOTraceFacts.no_exit unit(H.writeFlush(line position total d ms t0 extra))emitted code
    (H.write_no_exit _)Output).
 - intros[_[_ Impossible]];discriminate.
Qed.
End SourceParallelInstallHeartbeat.
