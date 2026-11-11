(** Compose typed actual constructor groups in exact consBlockCtors
    order, retaining each named value and all prior semantic readings.
    This generic finite installer is instantiated by the nested accepted
    constructor construction, not an assumption of the final model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall FormerCheckFacts EnvironmentGrowth TypedConstructorGroup.
Import ListNotations.
Unset Implicit Arguments.
Module TypedConstructorBatch.
Import BlockInstallation.
Lemma fresh_prefix:forall env cs rest,TypedConstructorGroup.FreshList env(cs++rest)->TypedConstructorGroup.FreshList env cs.
Proof.
  intros env cs rest[hn hf];split.
  - rewrite map_app in hn;exact(NoDup_app_remove_r _ _ hn).
  - intros cv nf hc;apply(hf cv nf);apply in_or_app;left;exact hc.
Qed.
Lemma fresh_after:forall np cs env rest,TypedConstructorGroup.FreshList env(cs++rest)->
  TypedConstructorGroup.FreshList(InductiveBlocks.consSumCtors np cs env)rest.
Proof.
  intros np cs;induction cs as[|[cv nf]cs ih];intros env rest hf;[exact hf|].
  apply ih;exact(TypedConstructorGroup.fresh_tail env cv nf(cs++rest)np hf).
Qed.
Section Batch.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(np:nat)(css:list(list(ConstantVal*nat)))
  (value:nat->nat->ConstantVal->(Name->nat)->V).
Local Abbreviation cval:=(em_cval model).
Hypothesis unique:Name_nodup(map(fun a=>cv_name(fst a))(concat css))=true.
Hypothesis closed_type_sound:forall cv,checkConstantVal ops env cv=ret tt->forall phi rho,
  WellDenoted cval env phi rho(cv_type cv)/\IsTy(interp cval env phi rho(cv_type cv)).
Hypothesis constant_checked:forall m cs,nth_error css m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->checkConstantVal ops env cv=ret tt.
Hypothesis value_congr:forall m cs,nth_error css m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  forall phi phi',(forall n,phi n=phi' n)->value m j cv phi=value m j cv phi'.
Hypothesis value_mem:forall m cs,nth_error css m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  forall phi rho,value m j cv phi ∈ˢ interp cval env phi rho(cv_type cv).
Definition install_group m cs(hc:nth_error css m=Some cs)env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows env cval env'(em_cval model'))(fresh:TypedConstructorGroup.FreshList env' cs):
  TypedConstructorGroup.GroupResult C M H np(value m)env' model' 0 cs.
Proof.
  eapply TypedConstructorGroup.install_tail with(env:=env)(model:=model)(ops:=ops)(cs:=cs);try eassumption.
  - exact(constant_checked m cs hc).
  - exact(value_congr m cs hc).
  - exact(value_mem m cs hc).
  - intros;assumption.
Defined.
Definition BatchResult env'(model':EnvModel env')m rest:=
  {out:EnvModel(InductiveBlocks.consBlockCtors np rest env') &
    EnvironmentGrowth.Grows env'(em_cval model')(InductiveBlocks.consBlockCtors np rest env')(em_cval out) /\
    forall l cs,nth_error rest l=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find(InductiveBlocks.consBlockCtors np rest env')(cv_name cv)=Some(CICtor cv np nf) /\
      forall phi,em_cval out(cv_name cv)phi=value(m+l)j cv phi}.
Definition install_tail:forall rest m env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env cval env'(em_cval model')->TypedConstructorGroup.FreshList env'(concat rest)->
  (forall l cs,nth_error rest l=Some cs->nth_error css(m+l)=Some cs)->BatchResult env' model' m rest.
Proof.
  induction rest as[|cs rest ih];intros m env' model' hg hf hp.
  - exists model';split;[constructor|intros[|l]cs hl;discriminate].
  - assert(hm:nth_error css m=Some cs)by(replace m with(m+0)by lia;apply(hp 0 cs);reflexivity).
    destruct(install_group m cs hm env' model' hg(fresh_prefix env' cs(concat rest)hf))as[next[hg1 hs1]].
    assert(hrest:forall l c,nth_error rest l=Some c->nth_error css(S m+l)=Some c).
    { intros l c hl;replace(S m+l)with(m+S l)by lia;apply(hp(S l)c);exact hl. }
    destruct(ih(S m)_ next(EnvironmentGrowth.grows_trans hg hg1)(fresh_after np cs env'(concat rest)hf)hrest)as[out[hg2 hs2]].
    exists out;split;[exact(EnvironmentGrowth.grows_trans hg1 hg2)|].
    intros[|l]cs' hcs j cv nf hc.
    + cbn[nth_error]in hcs;inversion hcs;subst cs';replace(m+0)with m by lia.
      destruct(hs1 j cv nf hc)as[hfind hvalue].
      destruct(EnvironmentGrowth.grows_find_value hg2(cv_name cv)hfind)as[hn he];split;[exact hn|].
      intro phi;change(em_cval out(cv_name cv)phi=value m j cv phi);rewrite(he phi);exact(hvalue phi).
    + replace(m+S l)with(S m+l)by lia;exact(hs2 l cs' hcs j cv nf hc).
Defined.
Lemma freshness:TypedConstructorGroup.FreshList env(concat css).
Proof.
  split;[apply FormerCheckFacts.name_nodup_true;exact unique|].
  intros cv nf inside;apply in_concat in inside as[cs[row ctor]];apply In_nth_error in row as[m atrow];apply In_nth_error in ctor as[j atctor].
  exact(proj1(checkConstantVal_inv ops env cv(constant_checked m cs atrow j cv nf atctor))).
Qed.
Definition installed:BatchResult env model 0 css.
Proof. apply(install_tail css 0 env model);[constructor|exact freshness|intros;assumption]. Defined.
End Batch.
End TypedConstructorBatch.
Print Assumptions TypedConstructorBatch.installed.
