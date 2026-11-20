(** The jobs <= 1 branch of Driver/Run.checkDeclsIO, including clocks,
    dedicated-worker error conversion, phase heartbeats and final stats.
    The single-owner refs are represented by values. Runtime.markPersistent
    uses its pinned source body [return a] and its result is discarded;
    task scheduling, allocation and native marking need native refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver SourceDiagnosticFailure
 SourceDiagnosticInstall SourceDiagnosticInstallFold SourceDiagnosticCheckFold SourceStats SourceStatsIO
 SourceDriverDiagnostic SourcePhaseText SourcePhaseIO SourceTimedInstall SourceDedicatedCheck
 SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIORequestFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceSerialDeclsIO.
Module F:=SourceDiagnosticFailure.
Module D:=SourceDriverDiagnostic.
Module I:=SourceDiagnosticInstallFold.
Module C:=SourceDiagnosticCheckFold.
Module A:=CachedInstallDriver.
Module T:=SourcePhaseText.
Module O:=SourcePhaseIO.
Module S:=SourceStats.
Definition mark(noMark:bool)(p:A.Accumulator):Program unit:=
 if noMark then Return tt else bind(Return(A.environment p))(fun _=>bind(Return(A.pendingChecks p))(fun _=>Return tt)).
Definition checkedValue(p:A.Accumulator)(result:D.Result unit):D.Result Env:=match result with
 |inl error=>inl error|inr _=>inr(SourceIndex.environment(A.environment p))end.
Definition finishCheck stride t0 tParse tCheck now ds p inst chk(result:D.Result unit):Program(D.Result Env):=
 O.finish stride
 [match result with inl error=>T.checkFailed(snd error)now t0 tCheck
 |inr _=>T.checkDone(length(A.pendingChecks p))now t0 tCheck end;
 T.checkSummary now t0 tParse tCheck 1]
 (SourceStatsIO.printStats(tParse-t0)(tCheck-tParse)(Some(now-tCheck))inst(T.installLabel ds)
 (Some chk)(T.checkLabel(A.pendingChecks p)))(checkedValue p result).
Definition checkPhase core stride t0 tParse tCheck ds p inst:Program(D.Result Env):=
 bind(request MonoMs)(fun tMark=>bind(O.heartbeat stride(T.marked tMark tCheck))(fun _=>
 bind(request MonoNanos)(fun tC0=>
 bind(SourceDedicatedCheck.run core stride(length(A.pendingChecks p))t0(A.environment p)(A.pendingChecks p))
 (fun '(st,result)=>bind(request MonoNanos)(fun tC1=>bind(request MonoMs)(fun now=>
 finishCheck stride t0 tParse tCheck now ds p inst(T.checkReport tC0 tC1 st)result)))))).
Definition afterInstall core stride total t0 tParse noMark ds inst(installed:F.Result A.Accumulator):Program(D.Result Env):=
 match installed with
 |inl error=>bind(request MonoMs)(fun now=>O.finish stride
  [T.installFailed(F.position error)total now t0 tParse;T.installSummary now t0 tParse]
  (SourceStatsIO.printStats(tParse-t0)(now-tParse)None inst(T.installLabel ds)None(fun _=>[]))
  (inl(F.source error,F.position error)))
 |inr p=>bind(request MonoMs)(fun tCheck=>
  bind(O.heartbeat stride(T.installDone total(length(A.pendingChecks p))tCheck t0 tParse))(fun _=>
  bind(mark noMark p)(fun _=>checkPhase core stride t0 tParse tCheck ds p inst)))end.
Definition run immediate core stride total t0 tParse noMark ds:Program(D.Result Env):=
 bind(request MonoNanos)(fun tI0=>
 bind(SourceTimedInstall.loop immediate stride total t0 ds 0 A.initial S.empty)(fun '(st,installed)=>
 bind(request MonoNanos)(fun tI1=>afterInstall core stride total t0 tParse noMark ds(T.installReport tI0 tI1 st)installed))).
Theorem finish_check_normal stride t0 tParse tCheck now ds p inst chk result events value:
 Runs(finishCheck stride t0 tParse tCheck now ds p inst chk result)events(Normal value)->
 value=checkedValue p result.
Proof. apply O.finish_normal. Qed.
Theorem check_phase_accepted core stride t0 tParse tCheck ds p inst events env:
 Runs(checkPhase core stride t0 tParse tCheck ds p inst)events(Normal(inr env))->
 env=SourceIndex.environment(A.environment p) /\ C.walk core(A.environment p)(A.pendingChecks p)=inr tt.
Proof.
 intro Run;destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Run)as[tMark[e1[E1[G1 Heartbeat]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Heartbeat)as[u[e2[e3[E2[Beat Start]]]]].
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Start)as[tC0[e4[E3[G3 Worker]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Worker)as[[st result][e5[e6[E4[Checked End]]]]].
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ End)as[tC1[e7[E5[G5 Now]]]].
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Now)as[now[e8[E6[G6 Finish]]]].
 pose proof(finish_check_normal stride t0 tParse tCheck now ds p inst(T.checkReport tC0 tC1 st)result e8(inr env)Finish)as Equal.
 destruct result as[error|[]];[discriminate|].
 inversion Equal;split;[reflexivity|eapply SourceDedicatedCheck.accepted;exact Checked].
Qed.
Theorem after_install_accepted core stride total t0 tParse noMark ds inst installed events env:
 Runs(afterInstall core stride total t0 tParse noMark ds inst installed)events(Normal(inr env))->
 exists p,installed=inr p /\ env=SourceIndex.environment(A.environment p) /\
 C.walk core(A.environment p)(A.pendingChecks p)=inr tt.
Proof.
 destruct installed as[error|p];intro Run.
 - destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Run)as[now[e1[E1[G1 Finish]]]].
   pose proof(O.finish_normal _ _ _ _ _ _ _ Finish)as Equal;discriminate.
 - destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Run)as[tCheck[e1[E1[G1 Beat]]]].
   destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Beat)as[u[e2[e3[E2[Heartbeat Mark]]]]].
   destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Mark)as[v[e4[e5[E3[Marked Check]]]]].
   exists p;split;[reflexivity|eapply check_phase_accepted;exact Check].
Qed.
Theorem accepted immediate core stride total t0 tParse noMark ds events env:
 Runs(run immediate core stride total t0 tParse noMark ds)events(Normal(inr env))->
 C.checkDecls immediate core ds=inr env.
Proof.
 intro Run;destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ Run)as[tI0[e1[E1[G1 Install]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Install)as[[st installed][e2[e3[E2[Installed End]]]]].
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoNanos _ _ _ End)as[tI1[e4[E3[G3 Next]]]].
 destruct(after_install_accepted core stride total t0 tParse noMark ds(T.installReport tI0 tI1 st)installed e4 env Next)
 as[p[Value[Environment Checks]]].
 destruct(SourceTimedInstall.normal immediate stride total t0 ds 0 A.initial S.empty e2 st installed Installed)as[Installation Count].
 unfold C.checkDecls;rewrite <-Installation,Value,Checks,Environment;reflexivity.
Qed.
Theorem mark_no_exit noMark p:NoExit(mark noMark p).
Proof. unfold mark;destruct noMark;[constructor|apply no_exit_bind;[constructor|intro;apply no_exit_bind;[constructor|intro;constructor]]]. Qed.
Theorem finish_check_no_exit stride t0 tParse tCheck now ds p inst chk result:
 NoExit(finishCheck stride t0 tParse tCheck now ds p inst chk result).
Proof. apply O.finish_no_exit;apply SourceStatsIO.no_exit_print. Qed.
Theorem check_phase_no_exit core stride t0 tParse tCheck ds p inst:
 NoExit(checkPhase core stride t0 tParse tCheck ds p inst).
Proof.
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro tMark].
 apply no_exit_bind;[apply O.heartbeat_no_exit|intro].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro tC0].
 apply no_exit_bind;[apply SourceDedicatedCheck.no_exit|intros[st result]].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro tC1].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro now;apply finish_check_no_exit].
Qed.
Theorem after_install_no_exit core stride total t0 tParse noMark ds inst installed:
 NoExit(afterInstall core stride total t0 tParse noMark ds inst installed).
Proof.
 destruct installed as[error|p];apply no_exit_bind;[apply(no_exit_request NatKind)|intro now|
 apply(no_exit_request NatKind)|intro tCheck].
 - apply O.finish_no_exit;apply SourceStatsIO.no_exit_print.
 - apply no_exit_bind;[apply O.heartbeat_no_exit|intro].
   apply no_exit_bind;[apply mark_no_exit|intro;apply check_phase_no_exit].
Qed.
Theorem no_exit immediate core stride total t0 tParse noMark ds:
 NoExit(run immediate core stride total t0 tParse noMark ds).
Proof.
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro tI0].
 apply no_exit_bind;[apply SourceTimedInstall.no_exit|intros[st installed]].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro tI1;apply after_install_no_exit].
Qed.
End SourceSerialDeclsIO.
Print Assumptions SourceSerialDeclsIO.accepted.
Print Assumptions SourceSerialDeclsIO.no_exit.
