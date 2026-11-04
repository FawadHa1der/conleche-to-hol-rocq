(** Actual core and outer normalization preserve raw constant resolution.
    The loop theorem retains source native-before-delta order and all
    beta, projection, major-preparation and iota branches. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreNative SourceShiftProjection
  SourceResolveSyntax SourceResolveLiteral SourceResolveNative SourceResolveMajor SourceResolveIota.
Unset Implicit Arguments.
Module SourceResolveReduction.
Import BlockInstallation SourceResolveSyntax.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel.
Section Reduction.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis calls:Calls env r.
Hypothesis values:Values env.
Hypothesis rules:Rules env.
Hypothesis heads:SourceResolveMajor.Installed env.
Hypothesis native:SourceResolveNative.Installed env.
Lemma delta:forall e v,R env e->CoreReduction.unfoldDefinition env e=Some v->R env v.
Proof.
  intros e v he hr;unfold CoreReduction.unfoldDefinition in hr;destruct(getAppFn e);try discriminate.
  destruct(Env_find env n)as[ci|]eqn:hfind;[destruct ci|];try discriminate.
  destruct(length l=?length(cv_lparams val));[|discriminate];inversion hr;subst;apply apps.
  - unfold R;rewrite levels;exact(values n val value hint hfind).
  - apply args;exact he.
Qed.
Lemma projection:forall mode d sn i e v,R env e->CoreReduction.reduceProjCore mode r env d sn i e=ret(Some v)->R env v.
Proof.
  intros mode d sn i e v he hr;rewrite SourceShiftProjection.reference in hr;apply bind_ok in hr as[w[hw hr]].
  pose proof(SourceResolveLiteral.projection env r calls d e w he hw)as hw'.
  unfold SourceShiftProjection.select in hr;destruct(Env_findProj env sn i)as[entry|];[|discriminate].
  destruct(getAppFn w);try discriminate.
  destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
    (length(getAppArgs w)=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.MajorPreparation.entryFireOk entry l);[|discriminate].
  destruct(CoreReduction.projCertAt env(verifiedChecks mode)n(getAppArgs w));[|discriminate].
  inversion hr;subst;apply nth,args;exact hw'.
Qed.
Lemma tail:forall mode cheap d w a v,R env w->R env a->
  (match w with ELam _ body=>CoreReduction.whnfCore r cheap env d(instantiate1 body a 0)
  |_=>step<-MajorPreparation.MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a);;
    match step with Some e=>CoreReduction.whnfCore r cheap env d e|None=>ret(EApp w a)end end)=ret v->R env v.
Proof.
  intros mode cheap d w a v hw ha hr;assert(happ:R env(EApp w a))by(apply app;auto).
  assert(hiota:forall v,MajorPreparation.MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a)=ret(Some v)->R env v).
  { intros z hz;exact(SourceResolveIota.run env r calls rules heads mode d(EApp w a)z happ hz). }
  destruct w;try solve[apply bind_ok in hr as[step[hs hr]];destruct step as[e|];[eapply core;[exact calls|exact(hiota e hs)|exact hr]|inversion hr;subst;exact happ]].
  change(constsResolve env w1&&constsResolve env w2=true)in hw;apply andb_true_iff in hw as[hA hB].
  eapply core;[exact calls| |exact hr];apply instantiate;assumption.
Qed.
Theorem core_body:forall mode cheap d e v,R env e->CoreReduction.whnfCoreBody mode r env cheap d e=ret v->R env v.
Proof.
  intros mode cheap d e v he hr;destruct e;cbn[CoreReduction.whnfCoreBody]in hr;try discriminate;try solve[inversion hr;subst;exact he].
  - apply app in he as[hf ha];apply bind_ok in hr as[w[hw hr]].
    eapply tail;[eapply core;[exact calls|exact hf|exact hw]|exact ha|exact hr].
  - change(constsResolve env e1&&constsResolve env e2&&constsResolve env e3=true)in he;
      repeat rewrite andb_true_iff in he;destruct he as[[ht hv]hb].
    eapply core;[exact calls| |exact hr];apply instantiate;assumption.
  - change(resolved env n&&constsResolve env e=true)in he;pose proof(proj2(proj1(andb_true_iff _ _)he))as hpe.
    apply bind_ok in hr as[c[hc hr]].
    assert(hc':R env c)by(destruct cheap;[eapply core|eapply normal];[exact calls|exact hpe|exact hc|exact calls|exact hpe|exact hc]).
    apply bind_ok in hr as[step[hs hr]];destruct step as[e'|];[|inversion hr;subst;exact he].
    eapply core;[exact calls|eapply projection;[exact hc'|exact hs]|exact hr].
Qed.
Theorem loop:forall fuel d e v,R env e->CoreReduction.whnfLoop r env d fuel e=ret v->R env v.
Proof.
  induction fuel as[|fuel ih];intros d e v he hr;[discriminate|].
  cbn[CoreReduction.whnfLoop CoreReduction.whnfStep]in hr;apply bind_ok in hr as[e1[h1 hr]];apply bind_ok in hr as[step[hs hr]].
  pose proof(core env r calls false d e e1 he h1)as he1.
  destruct step as[e2|].
  - eapply ih;[exact(SourceResolveNative.native env native r d e1 e2 hs)|exact hr].
  - destruct(CoreReduction.unfoldDefinition env e1)as[e2|]eqn:hd.
    + eapply ih;[exact(delta e1 e2 he1 hd)|exact hr].
    + inversion hr;subst;exact he1.
Qed.
Theorem normal_body:forall d e v,R env e->CoreReduction.whnfBody r env d e=ret v->R env v.
Proof. intros;eapply loop;eassumption. Qed.
End Reduction.
End SourceResolveReduction.
Print Assumptions SourceResolveReduction.core_body.
Print Assumptions SourceResolveReduction.normal_body.
