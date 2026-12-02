(** Inversion of the mixed source history derives the macro control's
    actual report/stop/counter witnesses. No separate operation-order or
    successful-commit certificate is an interpreter premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceParallelPostCommitProgram SourceParallelPostCommitControl
 SourceParallelPostCommitIO SourceParallelPostCommitCounterGet SourceParallelTaskReport SourceParallelTaskRegistration
 SourceParallelCommitCatchProgram SourceParallelRuntimeStopControlCleanup SourceParallelRuntimeMixedLive
 SourceTypedRefSwapCall SourceTypedRefGetCall SourceParallelCallerMachine SourceParallelRuntimeReferences
 SourceDiagnosticParallelCommit SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelPostCommitExecution.
Module P:=SourceParallelPostCommitProgram.
Module C:=SourceParallelPostCommitControl.
Module D:=SourceParallelPostCommitIO.
Module R:=SourceParallelTaskRegistration.
Module IO:=SourceIOEffects.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Local Notation Exec:=(P.Run mode fuel pins ds hash parts base gate jobs owner stride total t0).
Lemma nanos next before report events after reportAfter calls out:
 Exec(P.Nanos next)before report events after reportAfter calls out->
 exists value rest,events=P.External[IO.Response IO.MonoNanos(inr value)]::rest /\
 Exec(next value)before report rest after reportAfter calls out.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Lemma millis next before report events after reportAfter calls out:
 Exec(P.Millis next)before report events after reportAfter calls out->
 exists value rest,events=P.External[IO.Response IO.MonoMs(inr value)]::rest /\
 Exec(next value)before report rest after reportAfter calls out.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Lemma register replacement next before report events after reportAfter calls out:
 Exec(P.Register replacement next)before report events after reportAfter calls out->
 exists ticks written old rest,events=P.ReportStored replacement ticks::rest /\
 SourceTypedRefSwapCall.Call R.Report unit owner replacement report ticks written old /\
 Exec next before written rest after reportAfter calls out.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;eexists;eexists;split;[reflexivity|split;eassumption]. Qed.
Lemma stop resolve next before report events after reportAfter calls out:
 Exec(P.Stop resolve next)before report events after reportAfter calls out->
 exists mid rest,events=P.WorkersStopped resolve::rest /\
 SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs resolve owner before mid /\
 Exec next mid report rest after reportAfter calls out.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;split;[reflexivity|split;eassumption]. Qed.
Lemma counters next before report events after reportAfter calls out:
 Exec(P.Counters next)before report events after reportAfter calls out->
 exists ticks mid values rest,events=P.CountersRead values ticks::rest /\
 SourceParallelPostCommitCounterGet.Call SourceParallelRuntimeMixedLive.Value owner before mid values /\
 Exec(next values)mid report rest after reportAfter calls out.
Proof.
 intro Actual;inversion Actual;subst;eexists;eexists;eexists;eexists.
 split;[reflexivity|split;[split;[eexists;eassumption|eassumption]|eassumption]].
Qed.
Lemma output program before report events after reportAfter calls out:
 Exec(P.Output program)before report events after reportAfter calls out->
 exists observed,events=[P.External observed] /\ after=before /\ reportAfter=report /\ calls=[] /\ IO.Runs program observed out.
Proof. intro Actual;inversion Actual;subst;eexists;repeat split;try reflexivity;eassumption. Qed.
Lemma returned value before report events after reportAfter calls out:
 Exec(P.Return value)before report events after reportAfter calls out->
 events=[] /\ after=before /\ reportAfter=report /\ calls=[] /\ out=IO.Normal value.
Proof. intro Actual;inversion Actual;subst;repeat split;reflexivity. Qed.
Lemma diagnostic_tail times tE tF value before report events after reportAfter calls out:
 Exec(if 0<?stride then P.Counters(fun counters=>P.Output(D.finish times gate tE tF counters value))else P.Return value)
 before report events after reportAfter calls out->
 reportAfter=report /\ calls=[] /\ C.Diagnostics times gate stride owner tE tF value before(P.io events)after out.
Proof.
 destruct(0<?stride)eqn:Enabled;intro Actual.
 - apply Nat.ltb_lt in Enabled.
   destruct(counters _ _ _ _ _ _ _ _ Actual)as[ticks[mid[values[rest[Events[Read Tail]]]]]].
   destruct(output _ _ _ _ _ _ _ _ Tail)as[observed[Rest[After[Report[Calls Output]]]]].
   subst events rest after reportAfter calls;split;[reflexivity|split;[reflexivity|]].
   cbn[P.io];rewrite app_nil_r;eapply C.enabled;[exact Enabled|exact Read|exact Output].
 - apply Nat.ltb_ge in Enabled;assert(stride=0)by lia.
   destruct(returned _ _ _ _ _ _ _ _ Actual)as[Events[After[Report[Calls Out]]]].
   subst events after reportAfter calls out;split;[reflexivity|split;[reflexivity|]].
   apply C.disabled;assumption.
Qed.
Theorem suffix times tStart tasks result before report events after reportAfter calls out:
 Exec(P.suffix times gate jobs stride tStart tasks result)before report events after reportAfter calls out->
 exists tEnd tE tF ticks written old stopped rest,
 events=P.External[IO.Response IO.MonoNanos(inr tEnd)]::P.External[IO.Response IO.MonoMs(inr tE)]::
 P.ReportStored(SourceParallelTaskReport.report jobs tStart tEnd tasks)ticks::P.WorkersStopped(C.resolveAll result)::
 P.External[IO.Response IO.MonoMs(inr tF)]::rest /\
 calls=[] /\ reportAfter=written /\
 R.setReport owner jobs tStart tEnd tasks report ticks written old /\
 SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs(C.resolveAll result)owner before stopped /\
 C.Diagnostics times gate stride owner tE tF(SourceDiagnosticParallelCommit.public result)stopped(P.io rest)after out.
Proof.
 unfold P.suffix;intro Actual.
 destruct(nanos _ _ _ _ _ _ _ _ Actual)as[tEnd[e1[E1 R1]]].
 destruct(millis _ _ _ _ _ _ _ _ R1)as[tE[e2[E2 R2]]].
 destruct(register _ _ _ _ _ _ _ _ _ R2)as[ticks[written[old[e3[E3[Stored R3]]]]]].
 destruct(stop _ _ _ _ _ _ _ _ _ R3)as[stopped[e4[E4[Stop R4]]]].
 destruct(millis _ _ _ _ _ _ _ _ R4)as[tF[rest[E5 R5]]].
 destruct(diagnostic_tail _ _ _ _ _ _ _ _ _ _ _ R5)as[Report[Calls Diagnostics]].
 exists tEnd,tE,tF,ticks,written,old,stopped,rest.
 split;[rewrite E1,E2,E3,E4,E5;reflexivity|].
 split;[exact Calls|split;[exact Report|split;[exact Stored|split;assumption]]].
Qed.
End Program.
End SourceParallelPostCommitExecution.
