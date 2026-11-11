(** Generic named installation of a checked constructor group. The
    value typing and universe congruence are the only semantic inputs;
    the full nested constructor bridge supplies them from actual checks.
    This preserves all old readings and uses the exact source cons order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall FormerCheckFacts EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module TypedConstructorGroup.
Import BlockInstallation.
Definition FreshList env(cs:list(ConstantVal*nat)):=NoDup(map(fun a=>cv_name(fst a))cs) /\
  forall cv nf,In(cv,nf)cs->Env_find env(cv_name cv)=None.
Lemma fresh_tail:forall env cv nf cs np,FreshList env((cv,nf)::cs)->
  FreshList(mkEnv(CICtor cv np nf::env_consts env)(env_tables env))cs.
Proof.
  intros env cv nf cs np[hn hf];apply NoDup_cons_iff in hn as[ha hn];change(~In(cv_name cv)(map(fun a:ConstantVal*nat=>cv_name(fst a))cs))in ha;split;[exact hn|].
  intros c f hc;assert(hne:Name_eqb(cv_name cv)(cv_name c)=false).
  { apply Name_eqb_neq;intro he;apply ha;rewrite he;apply in_map with(f:=fun a:ConstantVal*nat=>cv_name(fst a))in hc;exact hc. }
  change((if Name_eqb(cv_name cv)(cv_name c)then Some(CICtor cv np nf)else Env_find env(cv_name c))=None);rewrite hne;apply(hf c f);right;exact hc.
Qed.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(np:nat)(cs:list(ConstantVal*nat))
  (value:nat->ConstantVal->(Name->nat)->V).
Local Abbreviation cval:=(em_cval model).
Hypothesis unique:Name_nodup(map(fun a=>cv_name(fst a))cs)=true.
Hypothesis closed_type_sound:forall cv,checkConstantVal ops env cv=ret tt->forall phi rho,
  WellDenoted cval env phi rho(cv_type cv)/\IsTy(interp cval env phi rho(cv_type cv)).
Hypothesis constant_checked:forall j cv nf,nth_error cs j=Some(cv,nf)->checkConstantVal ops env cv=ret tt.
Hypothesis value_congr:forall j cv nf,nth_error cs j=Some(cv,nf)->forall phi phi',(forall n,phi n=phi' n)->value j cv phi=value j cv phi'.
Hypothesis value_mem:forall j cv nf,nth_error cs j=Some(cv,nf)->forall phi rho,value j cv phi ∈ˢ interp cval env phi rho(cv_type cv).
Definition install_one env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows env cval env'(em_cval model'))j cv nf(hj:nth_error cs j=Some(cv,nf))
  (fresh:Env_find env'(cv_name cv)=None):EnvModel(mkEnv(CICtor cv np nf::env_consts env')(env_tables env')).
Proof.
  apply(extend_EnvModel_general env' model'(CICtor cv np nf)(value j cv)fresh).
  - exact(value_congr j cv nf hj).
  - intros phi rho;change(WellDenoted(em_cval model')env' phi rho(cv_type cv) /\
      IsTy(interp(em_cval model')env' phi rho(cv_type cv)) /\ value j cv phi ∈ˢ interp(em_cval model')env' phi rho(cv_type cv)).
    destruct(closed_type_sound cv(constant_checked j cv nf hj)phi rho)as[hw ht].
    destruct(GrowingReading.typed env cval env'(em_cval model')growth phi(cv_type cv)rho hw)as[he hw'];
      split;[exact hw'|rewrite he;split;[exact ht|exact(value_mem j cv nf hj phi rho)]].
  - intros v hv;discriminate.
  - intro he;change(cv_name cv=falseName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=emptyName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=eqName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
Defined.
Definition GroupResult env'(model':EnvModel env')j rest:=
  {out:EnvModel(InductiveBlocks.consSumCtors np rest env') &
    EnvironmentGrowth.Grows env'(em_cval model')(InductiveBlocks.consSumCtors np rest env')(em_cval out) /\
    forall l cv nf,nth_error rest l=Some(cv,nf)->
      Env_find(InductiveBlocks.consSumCtors np rest env')(cv_name cv)=Some(CICtor cv np nf) /\
      forall phi,em_cval out(cv_name cv)phi=value(j+l)cv phi}.
Definition install_tail:forall rest j env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env cval env'(em_cval model')->FreshList env' rest->
  (forall l cv nf,nth_error rest l=Some(cv,nf)->nth_error cs(j+l)=Some(cv,nf))->GroupResult env' model' j rest.
Proof.
  induction rest as[|[cv nf]rest ih];intros j env' model' hg hf hp.
  - exists model';split;[constructor|intros[|l]cv nf hl;discriminate].
  - assert(hj:nth_error cs j=Some(cv,nf))by(replace j with(j+0)by lia;apply(hp 0 cv nf);reflexivity).
    assert(hfresh:Env_find env'(cv_name cv)=None)by(apply(proj2 hf cv nf);left;reflexivity).
    set(next:=install_one env' model' hg j cv nf hj hfresh).
    assert(hstep:EnvironmentGrowth.Grows env'(em_cval model')
      (mkEnv(CICtor cv np nf::env_consts env')(env_tables env'))(em_cval next)).
    { apply EnvironmentGrowth.grows_step;[constructor|exact hfresh]. }
    assert(hrest:forall l c f,nth_error rest l=Some(c,f)->nth_error cs(S j+l)=Some(c,f)).
    { intros l c0 f hl;replace(S j+l)with(j+S l)by lia;apply(hp(S l)c0 f);exact hl. }
    destruct(ih(S j)_ next(EnvironmentGrowth.grows_trans hg hstep)(fresh_tail env' cv nf rest _ hf)hrest)as[out[ho hs]].
    exists out;split;[exact(EnvironmentGrowth.grows_trans hstep ho)|].
    intros[|l]c0 f0 hc.
    + cbn[nth_error]in hc;inversion hc;subst c0 f0;replace(j+0)with j by lia.
      assert(hhead:Env_find(mkEnv(CICtor cv np nf::env_consts env')(env_tables env'))(cv_name cv)=Some(CICtor cv np nf)).
      { change((if Name_eqb(cv_name cv)(cv_name cv)then Some(CICtor cv np nf)else Env_find env'(cv_name cv))=Some(CICtor cv np nf));rewrite Name_eqb_refl;reflexivity. }
      destruct(EnvironmentGrowth.grows_find_value ho(cv_name cv)hhead)as[hn he];split;[exact hn|].
      intro phi;change(em_cval out(cv_name cv)phi=value j cv phi);rewrite(he phi).
      change(extend_cval(em_cval model')(cv_name cv)(value j cv)(cv_name cv)phi=value j cv phi);unfold extend_cval;rewrite Name_eqb_refl;reflexivity.
    + replace(j+S l)with(S j+l)by lia;exact(hs l c0 f0 hc).
Defined.
Lemma freshness:FreshList env cs.
Proof.
  split;[apply FormerCheckFacts.name_nodup_true;exact unique|].
  intros cv nf hc;apply In_nth_error in hc as[j hj];exact(proj1(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))).
Qed.
Definition installed:GroupResult env model 0 cs.
Proof. apply(install_tail cs 0 env model);[constructor|exact freshness|intros;assumption]. Defined.
End Group.
End TypedConstructorGroup.
Print Assumptions TypedConstructorGroup.installed.
