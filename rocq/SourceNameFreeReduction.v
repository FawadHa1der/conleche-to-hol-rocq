(** Actual core and outer normalization preserve deep member-name absence.
    The loop theorem retains source native-before-delta order and all
    beta, projection, major-preparation and iota branches. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax MemberNameSyntax BlockInstall CoreReduction CoreNative SourceShiftProjection
  SourceNameFreeSyntax SourceNameFreeLiteral SourceNameFreeNative SourceNameFreeMajor SourceNameFreeIota.
Unset Implicit Arguments.
Module SourceNameFreeReduction.
Import BlockInstallation SourceNameFreeSyntax.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel.
Section Reduction.
Variables(env:Env)(names:list Name)(r:CoreReduction.Calls).
Hypothesis calls:Calls env names r.
Hypothesis values:Values env names.
Hypothesis rules:Rules env names.
Hypothesis heads:SourceNameFreeMajor.Installed env names.
Hypothesis native:SourceNameFreeNative.Installed env names.
Hypothesis constructors:Constructors env names.
Hypothesis nat_names:SourceNameFreeLiteral.NatNames env names.
Hypothesis string_names:SourceNameFreeLiteral.StringNames env names.
Lemma delta:forall e v,R names e->CoreReduction.unfoldDefinition env e=Some v->R names v.
Proof.
  intros e v he hr;unfold CoreReduction.unfoldDefinition in hr;destruct(getAppFn e)eqn:head_run;try discriminate.
  destruct(Env_find env n)as[ci|]eqn:hfind;[destruct ci|];try discriminate.
  destruct(length l=?length(cv_lparams val));[|discriminate];inversion hr;subst;apply apps.
  - unfold R;rewrite levels;exact(values n val value hint hfind(head_name e names n l he head_run)).
  - apply args;exact he.
Qed.
Lemma projection:forall mode d sn i e v,R names e->CoreReduction.reduceProjCore mode r env d sn i e=ret(Some v)->R names v.
Proof.
  intros mode d sn i e v he hr;rewrite SourceShiftProjection.reference in hr;apply bind_ok in hr as[w[hw hr]].
  pose proof(SourceNameFreeLiteral.projection env names r calls string_names d e w he hw)as hw'.
  unfold SourceShiftProjection.select in hr;destruct(Env_findProj env sn i)as[entry|];[|discriminate].
  destruct(getAppFn w);try discriminate.
  destruct(Name_eqb n(pe_ctor entry)&&(i<?pe_numFields entry)&&
    (length(getAppArgs w)=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.MajorPreparation.entryFireOk entry l);[|discriminate].
  destruct(CoreReduction.projCertAt env(verifiedChecks mode)n(getAppArgs w));[|discriminate].
  inversion hr;subst;apply nth,args;exact hw'.
Qed.
Lemma tail:forall mode cheap d w a v,R names w->R names a->
  (match w with ELam _ body=>CoreReduction.whnfCore r cheap env d(instantiate1 body a 0)
  |_=>step<-MajorPreparation.MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a);;
    match step with Some e=>CoreReduction.whnfCore r cheap env d e|None=>ret(EApp w a)end end)=ret v->R names v.
Proof.
  intros mode cheap d w a v hw ha hr;assert(happ:R names(EApp w a))by(apply app;auto).
  assert(hiota:forall v,MajorPreparation.MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp w a)=ret(Some v)->R names v).
  { intros z hz;exact(SourceNameFreeIota.run env names r calls rules heads constructors nat_names string_names mode d(EApp w a)z happ hz). }
  destruct w;try solve[apply bind_ok in hr as[step[hs hr]];destruct step as[e|];[eapply core;[exact calls|exact(hiota e hs)|exact hr]|inversion hr;subst;exact happ]].
  change(MemberNameSyntax.occDeep names w1||MemberNameSyntax.occDeep names w2=false)in hw;apply orb_false_iff in hw as[hA hB].
  eapply core;[exact calls| |exact hr];apply instantiate;assumption.
Qed.
Theorem core_body:forall mode cheap d e v,R names e->CoreReduction.whnfCoreBody mode r env cheap d e=ret v->R names v.
Proof.
  intros mode cheap d e v he hr;destruct e;cbn[CoreReduction.whnfCoreBody]in hr;try discriminate;try solve[inversion hr;subst;exact he].
  - apply app in he as[hf ha];apply bind_ok in hr as[w[hw hr]].
    eapply tail;[eapply core;[exact calls|exact hf|exact hw]|exact ha|exact hr].
  - change(MemberNameSyntax.occDeep names e1||MemberNameSyntax.occDeep names e2||MemberNameSyntax.occDeep names e3=false)in he;
      repeat rewrite orb_false_iff in he;destruct he as[[ht hv]hb].
    eapply core;[exact calls| |exact hr];apply instantiate;assumption.
  - change(R names e)in he;pose proof he as hpe.
    apply bind_ok in hr as[c[hc hr]].
    assert(hc':R names c)by(destruct cheap;[eapply core|eapply normal];[exact calls|exact hpe|exact hc|exact calls|exact hpe|exact hc]).
    apply bind_ok in hr as[step[hs hr]];destruct step as[e'|];[|inversion hr;subst;exact he].
    eapply core;[exact calls|eapply projection;[exact hc'|exact hs]|exact hr].
Qed.
Theorem loop:forall fuel d e v,R names e->CoreReduction.whnfLoop r env d fuel e=ret v->R names v.
Proof.
  induction fuel as[|fuel ih];intros d e v he hr;[discriminate|].
  cbn[CoreReduction.whnfLoop CoreReduction.whnfStep]in hr;apply bind_ok in hr as[e1[h1 hr]];apply bind_ok in hr as[step[hs hr]].
  pose proof(core env names r calls false d e e1 he h1)as he1.
  destruct step as[e2|].
  - eapply ih;[exact(SourceNameFreeNative.native env names native r d e1 e2 hs)|exact hr].
  - destruct(CoreReduction.unfoldDefinition env e1)as[e2|]eqn:hd.
    + eapply ih;[exact(delta e1 e2 he1 hd)|exact hr].
    + inversion hr;subst;exact he1.
Qed.
Theorem normal_body:forall d e v,R names e->CoreReduction.whnfBody r env d e=ret v->R names v.
Proof. intros;eapply loop;eassumption. Qed.
End Reduction.
End SourceNameFreeReduction.
Print Assumptions SourceNameFreeReduction.core_body.
Print Assumptions SourceNameFreeReduction.normal_body.
