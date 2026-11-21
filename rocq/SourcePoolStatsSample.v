(** Recover the measured publication sample from a successful actual
    timed-worker transition; no clock or statistics sample is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolStatsChanges SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences.
Unset Implicit Arguments.
Module SourcePoolStatsSample.
Module T:=SourcePoolTimedTasks.
Module S:=SourcePoolStatsChanges.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Theorem advancing core fe pcs w s out worker:nth_error(Q.workers(B.pool(T.tasks s)))w=Some worker->
 T.step core fe pcs(T.Advance w)s=Some out->exists local,nth_error(T.locals s)w=Some local /\
 T.allowed(Q.control worker)(T.timing local)=true /\ S.samples w s=S.update(Q.control worker)(T.timing local).
Proof.
 intros Worker Run;unfold T.step in Run;destruct(T.phase s);try discriminate.
 unfold T.advance in Run;rewrite Worker in Run;destruct(nth_error(T.locals s)w)as[local|]eqn:Local;[|discriminate].
 destruct(T.allowed(Q.control worker)(T.timing local))eqn:Allowed;[|discriminate].
 exists local;split;[reflexivity|split;[exact Allowed|unfold S.samples;rewrite Worker,Local;reflexivity]].
Qed.
End SourcePoolStatsSample.
Print Assumptions SourcePoolStatsSample.advancing.
