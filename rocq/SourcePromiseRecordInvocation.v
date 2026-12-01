(** The shared scheduler's concrete record action determines which caller
    invoked a reference. Physical ticks introduce no new invocation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseFineRecordAction SourceInstallInvocationTrace SourceInstallPublicationControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseRecordInvocation.
Module R:=SourcePromiseFineRecordAction.
Module I:=SourceInstallInvocationTrace.
Definition callers action:=match action with
 |R.Read owner|R.Claim owner|R.Publish owner _=>[owner]|R.Tick _=>[] end.
Theorem actual action cell out event:R.run action cell=Some(out,event)->
 I.RefStep R.W.Packet cell(callers action)event out.
Proof.
 destruct action;cbn[R.run callers].
 - destruct(R.R.get R.W.Packet owner cell)eqn:Call;[|discriminate].
   intro Result;injection Result as <- <-;eapply I.get;exact Call.
 - destruct(R.R.take R.W.Packet owner cell)eqn:Call;[|discriminate].
   intro Result;injection Result as <- <-;eapply I.take;exact Call.
 - destruct(R.R.publish R.W.Packet owner packet cell)eqn:Call;[|discriminate].
   intro Result;injection Result as <- <-;eapply I.publish;exact Call.
 - intro Call;eapply I.tick;exact Call.
Qed.
End SourcePromiseRecordInvocation.
