(** Complete source major preparation and stored iota RHS instantiation
    preserve raw name support, including the exact selected eta rule. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreLiterals CoreReduction
  SourceResolveSyntax SourceResolveLiteral SourceResolveMajor.
Unset Implicit Arguments.
Module SourceResolveIota.
Import BlockInstallation SourceResolveSyntax IotaExecution.
Section Iota.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis calls:Calls env r.
Hypothesis rules:Rules env.
Hypothesis heads:SourceResolveMajor.Installed env.
Lemma prepare:forall mode d c rs major v,SourceResolveMajor.Heads env rs->R env major->
  MajorPreparation.prepareMajor mode(CoreReduction.majorCalls r)env d c rs major=ret v->R env v.
Proof.
  intros mode d c rs major v hs hm hr;unfold MajorPreparation.prepareMajor in hr;destruct(recRuleK rs).
  - apply bind_ok in hr as[mk[hk hr]].
    pose proof(SourceResolveMajor.conversion env r calls mode d c rs major mk hs hm hk)as hmk.
    destruct(MajorPreparation.isCtorApp env mk);[eapply SourceResolveLiteral.major;[exact calls|exact hmk|exact hr]|inversion hr;subst;exact hmk].
  - apply bind_ok in hr as[me[he hr]].
    assert(hme:R env me).
    { destruct(CoreLiterals.CoreLiterals.isStrLit major);[inversion he;subst;exact hm|eapply SourceResolveMajor.conversion;[exact calls|exact hs|exact hm|exact he]]. }
    destruct(MajorPreparation.isCtorApp env me);[inversion hr;subst;exact hme|].
    apply bind_ok in hr as[m0[h0 hr]];apply bind_ok in hr as[m1[h1 hr]].
    pose proof(normal env r calls d me m0 hme h0)as hm0.
    pose proof(SourceResolveLiteral.major env r calls d m0 m1 hm0 h1)as hm1.
    eapply SourceResolveMajor.conversion;[exact calls|exact hs|exact hm1|exact hr].
Qed.
Lemma prepared:forall mode c cv mi rp rs us xs major d v,
  Env_find env c=Some(CIRec cv mi rp rs)->Forall(R env)xs->R env major->
  iotaPrepared mode(CoreReduction.checkerOps r)env d cv mi rp rs us xs major=ret(Some v)->R env v.
Proof.
  intros mode c cv mi rp rs us xs major d v hrec hx hm hr;unfold iotaPrepared in hr.
  destruct(getAppFn major);try discriminate;destruct(Env_find env n)as[ci|];[destruct ci|];try discriminate.
  destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rs)as[rl|]eqn:hfind;[|discriminate].
  destruct(length(getAppArgs major)=?rr_ctorParams rl+rr_nfields rl);[|discriminate].
  apply bind_ok in hr as[ok[hok hr]];destruct ok;[|discriminate];inversion hr;subst v;apply apps.
  - unfold R;rewrite levels;exact(proj1(Forall_forall _ _)(rules c cv mi rp rs hrec)rl(proj1(find_some _ _ hfind))).
  - apply Forall_app;split;[apply first;exact hx|apply skip,args;exact hm].
Qed.
Theorem run:forall mode d e v,R env e->MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d e=ret(Some v)->R env v.
Proof.
  intros mode d e v he hr;unfold MajorPreparation.runIota,iotaRec in hr.
  destruct(getAppFn e);try discriminate;destruct(Env_find env n)as[ci|]eqn:hrec;[destruct ci|];try discriminate.
  destruct((length(getAppArgs e)=?majorIdx+1)&&(length l=?length(cv_lparams val))&&isSome(peelPis(majorIdx+1)(cv_type val)));[|discriminate].
  apply bind_ok in hr as[major[hm hr]].
  pose proof(args e env he)as hx.
  eapply prepared;[exact hrec|exact hx| |exact hr].
  eapply prepare;[exact(heads n val majorIdx rulePrefix rules0 hrec)|apply nth;exact hx|exact hm].
Qed.
End Iota.
End SourceResolveIota.
Print Assumptions SourceResolveIota.run.
