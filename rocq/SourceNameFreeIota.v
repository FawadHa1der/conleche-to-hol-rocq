(** Complete source major preparation and stored iota RHS instantiation
    preserve deep member-name absence, including the exact selected eta rule. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreLiterals CoreReduction
  SourceNameFreeSyntax SourceNameFreeLiteral SourceNameFreeMajor.
Unset Implicit Arguments.
Module SourceNameFreeIota.
Import BlockInstallation SourceNameFreeSyntax IotaExecution.
Section Iota.
Variables(env:Env)(names:list Name)(r:CoreReduction.Calls).
Hypothesis calls:Calls env names r.
Hypothesis rules:Rules env names.
Hypothesis heads:SourceNameFreeMajor.Installed env names.
Hypothesis constructors:Constructors env names.
Hypothesis nat_names:SourceNameFreeLiteral.NatNames env names.
Hypothesis string_names:SourceNameFreeLiteral.StringNames env names.
Lemma prepare:forall mode d c rs major v,SourceNameFreeMajor.Heads env names rs->R names major->
  MajorPreparation.prepareMajor mode(CoreReduction.majorCalls r)env d c rs major=ret v->R names v.
Proof.
  intros mode d c rs major v hs hm hr;unfold MajorPreparation.prepareMajor in hr;destruct(recRuleK rs).
  - apply bind_ok in hr as[mk[hk hr]].
    pose proof(SourceNameFreeMajor.conversion env names r calls constructors mode d c rs major mk hs hm hk)as hmk.
    destruct(MajorPreparation.isCtorApp env mk);[eapply SourceNameFreeLiteral.major;[exact calls|exact nat_names|exact string_names|exact hmk|exact hr]|inversion hr;subst;exact hmk].
  - apply bind_ok in hr as[me[he hr]].
    assert(hme:R names me).
    { destruct(CoreLiterals.CoreLiterals.isStrLit major);[inversion he;subst;exact hm|eapply SourceNameFreeMajor.conversion;[exact calls|exact constructors|exact hs|exact hm|exact he]]. }
    destruct(MajorPreparation.isCtorApp env me);[inversion hr;subst;exact hme|].
    apply bind_ok in hr as[m0[h0 hr]];apply bind_ok in hr as[m1[h1 hr]].
    pose proof(normal env names r calls d me m0 hme h0)as hm0.
    pose proof(SourceNameFreeLiteral.major env names r calls nat_names string_names d m0 m1 hm0 h1)as hm1.
    eapply SourceNameFreeMajor.conversion;[exact calls|exact constructors|exact hs|exact hm1|exact hr].
Qed.
Lemma prepared:forall mode c cv mi rp rs us xs major d v,
  Env_find env c=Some(CIRec cv mi rp rs)->Name_mem c names=false->Forall(R names)xs->R names major->
  iotaPrepared mode(CoreReduction.checkerOps r)env d cv mi rp rs us xs major=ret(Some v)->R names v.
Proof.
  intros mode c cv mi rp rs us xs major d v hrec head_free hx hm hr;unfold iotaPrepared in hr.
  destruct(getAppFn major);try discriminate;destruct(Env_find env n)as[ci|];[destruct ci|];try discriminate.
  destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rs)as[rl|]eqn:hfind;[|discriminate].
  destruct(length(getAppArgs major)=?rr_ctorParams rl+rr_nfields rl);[|discriminate].
  apply bind_ok in hr as[ok[hok hr]];destruct ok;[|discriminate];inversion hr;subst v;apply apps.
  - unfold R;rewrite levels;exact(proj1(Forall_forall _ _)(rules c cv mi rp rs hrec head_free)rl(proj1(find_some _ _ hfind))).
  - apply Forall_app;split;[apply first;exact hx|apply skip,args;exact hm].
Qed.
Theorem run:forall mode d e v,R names e->MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d e=ret(Some v)->R names v.
Proof.
  intros mode d e v he hr;unfold MajorPreparation.runIota,iotaRec in hr.
  destruct(getAppFn e)eqn:head_run;try discriminate;destruct(Env_find env n)as[ci|]eqn:hrec;[destruct ci|];try discriminate.
  destruct((length(getAppArgs e)=?majorIdx+1)&&(length l=?length(cv_lparams val))&&isSome(peelPis(majorIdx+1)(cv_type val)));[|discriminate].
  apply bind_ok in hr as[major[hm hr]].
  pose proof(args e names he)as hx.
  pose proof(head_name e names n l he head_run)as head_free.
  eapply prepared;[exact hrec|exact head_free|exact hx| |exact hr].
  eapply prepare;[exact(heads n val majorIdx rulePrefix rules0 hrec head_free)|apply nth;exact hx|exact hm].
Qed.
End Iota.
End SourceNameFreeIota.
Print Assumptions SourceNameFreeIota.run.
