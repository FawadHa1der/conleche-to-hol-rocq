(** Execute the source consBlockInds order with actual LFP former values.
    Values are frozen against the original model; repeated fresh assignment
    preserves their declared types. Each member retains its own parameter
    telescope. Parameter agreement with constructors is a later typed bridge,
    and no equality of distinct telescope syntax is assumed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity FlatBlockAccess CurriedFormerInstall CurriedValueTransfer
  EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module FormerBlockInstallation.
Import BlockInstallation BlockPositivity.
Definition FreshList env cvs:=NoDup(map cv_name cvs) /\
  forall cv,In cv cvs->Env_find env(cv_name cv)=None.
Lemma fresh_tail:forall env cv cvs caps,FreshList env(cv::cvs)->
  FreshList(mkEnv(CIInd cv caps::env_consts env)(env_tables env))cvs.
Proof.
  intros env cv cvs caps[hn hf];apply NoDup_cons_iff in hn as[ha hn];split;[exact hn|].
  intros c hc;assert(hne:Name_eqb(cv_name cv)(cv_name c)=false).
  { apply Name_eqb_neq;intro he;apply ha;rewrite he;apply in_map;exact hc. }
  change((if Name_eqb(cv_name cv)(cv_name c)then Some(CIInd cv caps)else Env_find env(cv_name c))=None);rewrite hne;apply hf;right;exact hc.
Qed.
Section Block.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (pds:nat->list Expr)(sorts:nat->Level)(p:InductiveBlocks.BlockShape)(isRec:bool).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Definition value i phi:=CurriedFormerInstallation.curried C M H cval env phi ctx(Level_eval phi(ctxSort ctx))
  (fun q=>Level_eval phi(isorts q))ids data base(pds i)i.
Record Former(i:nat)(cv:ConstantVal):Prop:={
  former_bound:i<length(ctxNames ctx);
  former_checked:checkConstantVal ops env cv=ret tt;
  former_shape:cv_type cv=InductiveBlocks.mkPis(pds i)(InductiveBlocks.mkPis(ids i)(ESort(sorts i)));
  former_sort:forall phi,Level_eval phi(sorts i)=Level_eval phi(ctxSort ctx);
  former_reading:forall phi rho,WellDenoted cval env phi rho(cv_type cv) /\ IsTy(interp cval env phi rho(cv_type cv))
}.
Lemma value_congr:forall i, i<length(ctxNames ctx)->forall phi phi',
  (forall n,phi n=phi' n)->value i phi=value i phi'.
Proof.
  intros i hi phi phi' he;exact(CurriedValueTransfer.former_phi_congr C M H cval env ctx(ctxSort ctx)isorts ids data base(pds i)
    (@em_cval_congr V ST env model)phi phi' he i hi).
Qed.
Lemma value_mem:forall i cv,Former i cv->forall phi rho,value i phi ∈ˢ interp cval env phi rho(cv_type cv).
Proof.
  intros i cv[hi hc hs hu hr]phi rho.
  pose proof(CurriedFormerInstallation.curried_mem C M H cval env phi ctx(Level_eval phi(ctxSort ctx))
    (fun q=>Level_eval phi(isorts q))ids data base(pds i)i(sorts i)hi(hu phi))as hv.
  rewrite <-hs in hv;destruct(checkConstantVal_inv ops env cv hc)as[h1[h2[h3[hbound rest]]]].
  rewrite(interp_closed cval env phi(cv_type cv)base rho hbound)in hv;exact hv.
Qed.
Definition install_one env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows env cval env'(em_cval model'))i cv caps
  (valid:Former i cv)(fresh:Env_find env'(cv_name cv)=None):
  EnvModel(mkEnv(CIInd cv caps::env_consts env')(env_tables env')).
Proof.
  apply(extend_EnvModel_general env' model'(CIInd cv caps)(value i)fresh).
  - exact(value_congr i(former_bound i cv valid)).
  - intros phi rho;change(WellDenoted(em_cval model')env' phi rho(cv_type cv) /\
      IsTy(interp(em_cval model')env' phi rho(cv_type cv)) /\ value i phi ∈ˢ interp(em_cval model')env' phi rho(cv_type cv)).
    destruct(former_reading i cv valid phi rho)as[hw ht].
    destruct(GrowingReading.typed env cval env'(em_cval model')growth phi(cv_type cv)rho hw)as[he hw'];
      split;[exact hw'|rewrite he;split;[exact ht|exact(value_mem i cv valid phi rho)]].
  - intros v hv;discriminate.
  - intro he;change(cv_name cv=falseName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(former_checked i cv valid))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=emptyName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(former_checked i cv valid))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=eqName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(former_checked i cv valid))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
Defined.
Definition BlockResult env'(model':EnvModel env')i cvs:=
  {out:EnvModel(InductiveBlocks.consBlockInds p isRec cvs i env') &
    EnvironmentGrowth.Grows env'(em_cval model')(InductiveBlocks.consBlockInds p isRec cvs i env')(em_cval out) /\
    forall j cv,nth_error cvs j=Some cv->
      Env_find(InductiveBlocks.consBlockInds p isRec cvs i env')(cv_name cv)=Some(CIInd cv(InductiveBlocks.blockCapsAt p(i+j)isRec)) /\
      forall phi,em_cval out(cv_name cv)phi=value(i+j)phi}.
Definition install:forall cvs i env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env cval env'(em_cval model')->FreshList env' cvs->
  (forall j cv,nth_error cvs j=Some cv->Former(i+j)cv)->BlockResult env' model' i cvs.
Proof.
  induction cvs as[|cv cvs ih];intros i env' model' hg hf hv.
  - exists model';split;[constructor|intros j c hc;destruct j;discriminate].
  - assert(hv0:Former i cv)by(replace i with(i+0)by lia;apply(hv 0 cv);reflexivity).
    assert(hfresh:Env_find env'(cv_name cv)=None)by(apply(proj2 hf);left;reflexivity).
    set(next:=install_one env' model' hg i cv(InductiveBlocks.blockCapsAt p i isRec)hv0 hfresh).
    assert(hstep:EnvironmentGrowth.Grows env'(em_cval model')
      (mkEnv(CIInd cv(InductiveBlocks.blockCapsAt p i isRec)::env_consts env')(env_tables env'))(em_cval next)).
    { apply EnvironmentGrowth.grows_step;[constructor|exact hfresh]. }
    assert(hrest:forall j c,nth_error cvs j=Some c->Former(S i+j)c).
    { intros j c hc;replace(S i+j)with(i+S j)by lia;apply(hv(S j)c);exact hc. }
    destruct(ih(S i)_ next(EnvironmentGrowth.grows_trans hg hstep)(fresh_tail env' cv cvs _ hf)hrest)as[out[ho hs]].
    exists out;split;[exact(EnvironmentGrowth.grows_trans hstep ho)|].
    intros[|j]c hc.
    + cbn[nth_error]in hc;inversion hc;subst c;replace(i+0)with i by lia.
      assert(hhead:Env_find(mkEnv(CIInd cv(InductiveBlocks.blockCapsAt p i isRec)::env_consts env')(env_tables env'))(cv_name cv)=Some(CIInd cv(InductiveBlocks.blockCapsAt p i isRec))).
      { change((if Name_eqb(cv_name cv)(cv_name cv)then Some(CIInd cv(InductiveBlocks.blockCapsAt p i isRec))else Env_find env'(cv_name cv))=Some(CIInd cv(InductiveBlocks.blockCapsAt p i isRec)));rewrite Name_eqb_refl;reflexivity. }
      destruct(EnvironmentGrowth.grows_find_value ho(cv_name cv)hhead)as[hn he];split;[exact hn|].
      intro phi;change(em_cval out(cv_name cv)phi=value i phi);rewrite(he phi);change(extend_cval(em_cval model')(cv_name cv)(value i)(cv_name cv)phi=value i phi).
      unfold extend_cval;rewrite Name_eqb_refl;reflexivity.
    + replace(i+S j)with(S i+j)by lia;exact(hs j c hc).
Defined.
End Block.
End FormerBlockInstallation.
Print Assumptions FormerBlockInstallation.install.
