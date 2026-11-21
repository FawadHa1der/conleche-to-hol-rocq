(** Source checkPool after all task handles have been waited in order:
    the final clock, exact report, worker failure conversion, and result
    table collection. Replies are completed task values, not checker
    verdicts supplied by the environment. Their production is linked by
    the worker/task execution semantics separately. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import SourcePoolWaitResults SourceStats SourceCheckError SourceDriverDiagnostic
 SourceDiagnosticPoolResults SourceDiagnosticFailure CachedPoolResults CachedPending
 SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIORequestFacts ScanTypes.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourcePoolWaitIO.
Module W:=SourcePoolWaitResults.
Module D:=SourceDriverDiagnostic.
Module S:=SourceStats.
Module F:=SourceDiagnosticFailure.
Definition workerFailure(error:Text):D.Failure:=
 (SourceCheckError.Internal(ScanTypes.bytes("check phase: a worker failed: "%string)++error),0).
Definition verdict pcs(acc:W.Acc):D.Result unit:=match W.failure acc with
 |Some error=>inl(workerFailure error)
 |None=>D.fromCheck(SourceDiagnosticPoolResults.collect pcs
   (CachedPoolResults.merge(F.Result nat)(repeat None(List.length pcs))(W.groups acc))0)end.
Definition report workers tStart tEnd(acc:W.Acc):=
 S.mkPoolRep(ScanTypes.bytes("check pool"%string))workers None tStart tEnd(W.stats acc).
Definition finish workers pcs tStart acc:Program(S.PoolRep*D.Result unit):=
 bind(request MonoNanos)(fun tEnd=>Return(report workers tStart tEnd acc,verdict pcs acc)).
Definition waited workers pcs tStart replies:=finish workers pcs tStart(W.gather replies W.initial).
Theorem worker_code error:D.code(workerFailure error)=3.
Proof. reflexivity. Qed.
Theorem failed workers pcs tStart replies error events rep result:
 W.lastError replies=Some error->
 Runs(waited workers pcs tStart replies)events(Normal(rep,result))->
 result=inl(workerFailure error) /\ D.code(workerFailure error)=3.
Proof.
 intros Last Run;destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Run)
 as[tEnd[rest[Events[Clock Finished]]]].
 inversion Finished;subst;split;[|reflexivity].
 unfold verdict;rewrite W.failure_exact,Last;reflexivity.
Qed.
Theorem accepted workers pcs tStart replies events rep:
 Runs(waited workers pcs tStart replies)events(Normal(rep,inr tt))->
 W.lastError replies=None /\
 SourceDiagnosticPoolResults.collect pcs
 (CachedPoolResults.merge(F.Result nat)(repeat None(List.length pcs))(W.groups(W.gather replies W.initial)))0=inr tt.
Proof.
 intro Run;destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Run)
 as[tEnd[rest[Events[Clock Finished]]]].
 assert(Equal:verdict pcs(W.gather replies W.initial)=inr tt)by(inversion Finished;reflexivity).
 unfold verdict in Equal;rewrite W.failure_exact in Equal;destruct(W.lastError replies)as[error|]eqn:Last.
 - discriminate.
 - split;[reflexivity|].
   apply D.accepted;exact Equal.
Qed.
Theorem no_exit workers pcs tStart replies:NoExit(waited workers pcs tStart replies).
Proof. apply no_exit_bind;[apply(no_exit_request NatKind)|intro;constructor]. Qed.
End SourcePoolWaitIO.
Print Assumptions SourcePoolWaitIO.failed.
Print Assumptions SourcePoolWaitIO.accepted.
Print Assumptions SourcePoolWaitIO.no_exit.
