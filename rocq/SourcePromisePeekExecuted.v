(** The source peekDone program obtains its packet from a real returned
    reference read. The surrounding single shared execution establishes
    the computed packet in its later promise view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseCallerReply
 SourcePromiseFineSchedulerExecution SourcePromiseFineHistory SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromisePeekExecuted.
Module K:=SourcePromiseCallerScheduler.
Module R:=SourcePromiseRecordCall.
Module S:=SourcePromiseFineSchedulerExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma append before middle after:
 K.Runs mode fuel pins ds hash parts base gate jobs before middle->
 K.Runs mode fuel pins ds hash parts base gate jobs middle after->
 K.Runs mode fuel pins ds hash parts base gate jobs before after.
Proof. intro Prefix;induction Prefix;intro Suffix;[exact Suffix|eapply K.more;[exact H|apply IHPrefix;exact Suffix]]. Qed.
Theorem exact owner key before after final packet:
 0<parts->K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)before->
 R.Runs mode fuel pins ds hash parts base gate jobs owner key(R.state before(R.Begin R.Peek))
  (R.state after(R.Done(R.Peeked(Some packet))))->
 K.Runs mode fuel pins ds hash parts base gate jobs after final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(B.promises(S.body(K.shared final)))key.
Proof.
 intros Parts Prefix Call Suffix.
 destruct(R.peek_reply mode fuel pins ds hash parts base gate jobs owner key before after packet Call)as[cell[At Reply]].
 eapply SourcePromiseCallerReply.exact.
 - exact Parts.
 - eapply append;[exact Prefix|exact(R.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)].
 - exact Suffix.
 - exact At.
 - exact Reply.
Qed.
End Program.
End SourcePromisePeekExecuted.
