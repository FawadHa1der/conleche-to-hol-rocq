(** Actual cached head-normalization step, with the optimized whole-spine
    path, cheap projection branch, uniform zeta and exact done/continue
    outputs. Every continued term is proved framed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreKnot
  ResultRefinement ReductionRefinement CoreFuelMonotonicity SourceFrame SourceReduction SourceSpines SourceScopes
  SpinalReduction SpinalCoreLoop CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedPrimitiveSyntax CachedIotaLists CachedStoredFrames CachedIotaFrames CachedSpinalReduction
  CachedProjectionReduction CachedProjectionFrames.
Import ListNotations.
Unset Implicit Arguments.
Module CachedCoreStep.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement SpinalReduction.
Definition scrutineeI r(cheap:bool)d e:=if cheap then CachedCoreCalls.whnfCore r true d e else CachedCoreCalls.whnf r d e.
Definition stepI mode r fe cheap d e:CheckCM Step:=match e with
  |ESort _|EFVar _ _|EForall _ _|ELam _ _|EConst _ _|ELit _=>retC(Done e)
  |EApp _ _=>bindC(CachedCoreCalls.whnfCore r cheap d(getAppFn e))(fun v=>
    CachedSpinalReduction.whnfAppI mode r fe d v(getAppArgs e))
  |EProj sn i pe=>bindC(scrutineeI r cheap d pe)(fun c=>
    bindC(CachedProjectionReduction.reduceProjCoreI mode r fe d sn i c)(fun red=>
      retC(match red with Some e'=>Continue e'|None=>Done e end)))
  |ELet _ v b=>bindC(CachedPrimitiveSyntax.inst1M b v 0)(fun e'=>retC(Continue e'))
  |EBVar _=>fun _=>fail Unsupported CoreReductionUnsupported end.
Lemma core_call:forall mode env r,CachedFramedCalls.Related mode env r ->forall cheap s d e v out,
  CSOK mode env s ->Frame d e ->CachedCoreCalls.whnfCore r cheap d e s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,CoreReduction.whnfCore(CoreKnot.pureKnot mode fuel)cheap env d e=ret v.
Proof. intros mode env r calls[]s d e v out hs he hr;[exact(CachedFramedCalls.core mode env r calls true s d e hs he v out hr)|exact(CachedFramedCalls.core mode env r calls false s d e hs he v out hr)]. Qed.
Lemma scrutinee_call:forall mode env r,CachedFramedCalls.Related mode env r ->forall cheap s d e v out,
  CSOK mode env s ->Frame d e ->scrutineeI r cheap d e s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,SpinalCoreLoop.scrutinee(CoreKnot.pureKnot mode fuel)env cheap d e=ret v.
Proof.
  intros mode env r calls[]s d e v out hs he hr;[exact(core_call mode env r calls true s d e v out hs he hr)|exact(CachedFramedCalls.normal mode env r calls s d e hs he v out hr)].
Qed.
Theorem simulation:forall mode env fe r,
  (forall n,SourceIndex.find fe n=Env_find env n) ->(forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  CachedFramedCalls.Related mode env r ->SourceScopes.Scoped env ->CachedStoredFrames.RulesScope env ->CachedIotaFrames.RhsScope env ->
  forall s cheap d e st out,CSOK mode env s ->Frame d e ->stepI mode r fe cheap d e s=ret(st,out) ->
  CSOK mode env out /\CachedSpinalReduction.Framed d st /\exists fuel,
    SpinalCoreLoop.step mode(CoreKnot.pureKnot mode fuel)env cheap d e=ret st.
Proof.
  intros mode env fe r lookup projections calls scopes ruleScopes rhsScopes s cheap d e st out hs he hr.
  destruct e;try(inversion hr;subst;split;[exact hs|split;[exact he|exists 0;reflexivity]]);try discriminate.
  - assert(hhead:Frame d(getAppFn(EApp e1 e2))).
    { pose proof(proj1(SourceSpines.frame(getAppArgs(EApp e1 e2))d(getAppFn(EApp e1 e2))))as hh;rewrite mkAppN_getApp in hh;exact(proj1(hh he)). }
    cbn[stepI]in hr;unfold bindC in hr;apply bind_ok in hr as[[v post][hv hr]];cbn[fst snd]in hr.
    destruct(core_call mode env r calls cheap s d(getAppFn(EApp e1 e2))v post hs hhead hv)as[hp[hfv[fh hph]]].
    destruct(CachedSpinalReduction.simulation mode env fe r lookup projections calls scopes ruleScopes rhsScopes
      (getAppArgs(EApp e1 e2))post d v st out hp hfv(CachedIotaLists.args_frame d(EApp e1 e2)he)hr)as[ho[hfs[fa hpa]]].
    split;[exact ho|split;[exact hfs|exists(Nat.max fh fa)]];cbn[SpinalCoreLoop.step].
    rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fh(Nat.max fh fa)(Nat.le_max_l fh fa)mode)cheap env d(getAppFn(EApp e1 e2))v hph);cbn[bind ret].
    exact(CachedSpinalReduction.step_refines(getAppArgs(EApp e1 e2))_ _(CoreFuelMonotonicity.all_slots fa(Nat.max fh fa)(Nat.le_max_r fh fa)mode)mode env d v st hpa).
  - cbn[stepI]in hr;unfold bindC in hr;rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
    inversion hr;subst;split;[exact hs|split;[|exists 0;reflexivity]].
    unfold CachedSpinalReduction.Framed;apply SourceReduction.frame_let in he as[_[hv[hw[hb hl]]]];apply frame_instantiate;assumption.
  - cbn[stepI]in hr;unfold bindC in hr;apply bind_ok in hr as[[c post][hc hr]];cbn[fst snd]in hr.
    assert(hpe:Frame d e)by exact he.
    destruct(scrutinee_call mode env r calls cheap s d e c post hs hpe hc)as[hp[hfc[fc hpc]]].
    apply bind_ok in hr as[[red post'][hpj hr]];cbn[fst snd]in hr;inversion hr;subst st post'.
    destruct(CachedProjectionReduction.simulation fe env lookup projections mode r calls post d n n0 c red out hp hfc hpj)as[ho[fp hpp]].
    split;[exact ho|split].
    + destruct red as[v|];[|exact he].
      eapply CachedProjectionFrames.result_frame;[exact lookup|exact calls|exact hp|exact hfc|exact hpj].
    + exists(Nat.max fc fp);cbn[SpinalCoreLoop.step].
      rewrite(SpinalCoreLoop.scrutinee_mono mode fc(Nat.max fc fp)env cheap d e c(Nat.le_max_l fc fp)hpc);cbn[bind ret].
      rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fp(Nat.max fc fp)(Nat.le_max_r fc fp)mode)mode env d n n0 c red hpp);reflexivity.
Qed.
End CachedCoreStep.
Print Assumptions CachedCoreStep.simulation.
