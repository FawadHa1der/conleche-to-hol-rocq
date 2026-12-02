(** Executing the literal mixed program supplies every operation witness
    used by the postcommit control and its foundation theorem. The IO
    projection discards reference/stop labels only after deriving their
    order and concrete state transitions from the interpreter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelPostCommitProgram SourceParallelPostCommitExecution
 SourceParallelPostCommitControl SourceParallelPostCommitIO SourceParallelCommitCatchProgram SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelPostCommitProgramRefinement.
Module P:=SourceParallelPostCommitProgram.
Module E:=SourceParallelPostCommitExecution.
Module C:=SourceParallelPostCommitControl.
Module D:=SourceParallelPostCommitIO.
Module IO:=SourceIOEffects.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total:nat)(times:D.Times).
Local Notation Exec:=(P.Run mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)).
Lemma commit program next before report events after reportAfter calls out:
 Exec(P.Commit program next)before report events after reportAfter calls out->
 (exists prefix mid first result rest tail,
  events=P.External prefix::rest /\ calls=first++tail /\
  SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)
   program before prefix mid first(IO.Normal result) /\
  Exec(next result)mid report rest after reportAfter tail out) \/
 (exists prefix error,events=[P.External prefix] /\ out=IO.Fault error /\ reportAfter=report /\
  SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)
   program before prefix after calls(IO.Fault error)).
Proof.
 intro Actual;inversion Actual;subst.
 - left;do 6 eexists;split;[reflexivity|split;[reflexivity|split;eassumption]].
 - right;do 2 eexists;split;[reflexivity|split;[reflexivity|split;[reflexivity|eassumption]]].
Qed.
Theorem actual tStart tasks program before report events after reportAfter calls out:
 Exec(P.whole times gate jobs stride tStart tasks program)before report events after reportAfter calls out->
 C.Run mode fuel pins ds hash parts base gate jobs owner stride total times tStart tasks
  program before report(P.io events)after reportAfter calls out.
Proof.
 intro Actual;destruct(commit _ _ _ _ _ _ _ _ _ Actual)as
 [[prefix[mid[first[result[rest[tail[Events[Calls[Caught Tail]]]]]]]]]|[prefix[error[Events[Out[Report Caught]]]]]].
 - destruct(E.suffix mode fuel pins ds hash parts base gate jobs owner stride total(D.t0 times)
    times tStart tasks result mid report rest after reportAfter tail out Tail)
   as[tEnd[tE[tF[ticks[written[old[stopped[last[Rest[Empty[Report[Stored[Stop Diagnostics]]]]]]]]]]]]].
   subst tail;rewrite app_nil_r in Calls;subst calls reportAfter.
   rewrite Events,Rest;cbn[P.io].
   eapply C.finished;[exact Caught|exact Stored|exact Stop|exact Diagnostics].
 - subst out reportAfter;rewrite Events;cbn[P.io];rewrite app_nil_r.
   apply C.failed;exact Caught.
Qed.
End Program.
End SourceParallelPostCommitProgramRefinement.
