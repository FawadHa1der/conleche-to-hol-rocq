(** Structure eta before projection tables are installed. The actual
    source certificate can succeed only at zero fields. A raw signature
    invariant supplies the constructor's stored telescope, and unitlike
    carrier membership proves equality. The inference/normalization calls
    are the actual knot, whose Pi rigidity justifies hereditary IO typing. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax LevelCompare Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping SourceFrame SourceContext SourceClaims SourceSpines SourceDefEq SourceQuick SpineModel
  MajorPreparation CoreReduction CoreKnot CoreCertificates SourceUnitCertificate NullaryConstructorTyping.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNullaryEta.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame SourceContext CoreReduction CoreKnot.
Definition Metadata(env:Env):Prop:=forall T former caps,
  Env_find env T=Some(CIInd former caps)->caps_eta caps=true->Name_mem T reservedBasisNames=false->
  caps_etaFields caps=0->caps_unitlike caps=true /\caps_unitParams caps=caps_etaParams caps /\
  forall ctor np nf,Env_find env(caps_etaCtor caps)=Some(CICtor ctor np nf)->
    np=caps_etaParams caps /\nf=0 /\exists ds,
    InductiveBlocks.stripPis np(cv_type ctor)=Some(ds,
      mkAppN(EConst T(map LParam(cv_lparams ctor)))(structPsAt 0 np)).
Lemma no_slots:forall env,env_tables env=[]->forall T n,MajorPreparation.towerSlotsAll env T n=true->n=0.
Proof.
  intros env ht T[|n]hs;[reflexivity|].
  cbn[MajorPreparation.towerSlotsAll seq forallb]in hs.
  unfold Env_findProj,Env_findTable in hs;rewrite ht in hs;destruct(Env_find env T);discriminate.
Qed.
Lemma names_equal:forall xs ys,CoreCertificates.namesEq xs ys=true->xs=ys.
Proof.
  induction xs;intros[|y ys]h;simpl in h;try discriminate;[reflexivity|].
  apply andb_true_iff in h as[he ht];apply Name_eqb_eq in he;subst y;f_equal;apply IHxs;exact ht.
Qed.
Lemma rehead_frame:forall a c us T vs d,getAppFn a=EConst c us->Frame d a->
  Frame d(mkAppN(EConst T vs)(getAppArgs a)).
Proof.
  intros a c us T vs d hh hf;rewrite <-(mkAppN_getApp a),hh in hf.
  apply SourceSpines.frame in hf;apply SourceSpines.frame;split;[split;[reflexivity|split;[reflexivity|intros l hi;contradiction]]|exact(proj2 hf)].
Qed.
Lemma rehead_leaves:forall a T vs,LeavesSub(mkAppN(EConst T vs)(getAppArgs a))a.
Proof.
  intros a T vs l hl;apply SourceSpines.leaves in hl as[hl|[x[hx hl]]];[contradiction|].
  rewrite <-(mkAppN_getApp a);apply SourceSpines.leaves;right;exists x;auto.
Qed.
Section Soundness.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation r:=(pureKnot mode fuel).
Hypothesis tables:env_tables env=[].
Hypothesis metadata:Metadata env.
Hypothesis units:SourceUnitCertificate.UnitTypes env cv.
Hypothesis io:forall d e T,inferIO r env d e=ret T->SourceClaims.IO env model phi d e T.
Hypothesis normal:forall d e nf,whnf r env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis equal:forall d a b,defeq r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem sound:forall d a b,CoreCertificates.structEtaCert r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Proof.
  intros d a b hr;unfold CoreCertificates.structEtaCert in hr.
  destruct(CoreCertificates.etaCtorShape env a);[|discriminate].
  apply bind_ok in hr as[tb[hib hr]];apply bind_ok in hr as[wtb[hnb hr]].
  unfold CoreCertificates.structEtaCertWith in hr.
  destruct(getAppFn a)as[i|i ty|u|c us|f x|A x|A x|A x y|lit|sn idx sub]eqn:ha;try discriminate.
  destruct(Env_find env c)as[ci|]eqn:hc;[|discriminate].
  destruct ci as[cva|cva value hint|cva|cva caps|ctor np nf|cva mi rp rules];try discriminate.
  destruct(length(getAppArgs a)=?np+nf)eqn:hlen;[|discriminate];apply Nat.eqb_eq in hlen.
  destruct(getAppFn wtb)as[i|i ty|u|T vs|f x|A x|A x|A x y|lit|sn idx sub]eqn:ht;try discriminate.
  destruct(Env_find env T)as[ci|]eqn:hT;[|discriminate].
  destruct ci as[cva|cva value hint|cva|former caps|cva p f|cva mi rp rules];try discriminate.
  match type of hr with context[if ?g then _ else _]=>destruct g eqn:hguard end;[|discriminate].
  repeat rewrite andb_true_iff in hguard.
  assert(heta:caps_eta caps=true)by tauto.
  assert(hname:Name_eqb(caps_etaCtor caps)c=true)by tauto;apply Name_eqb_eq in hname.
  assert(hreserved:Name_mem T reservedBasisNames=false)by(apply negb_true_iff;tauto).
  assert(hwt:length(getAppArgs wtb)=caps_etaParams caps)by(apply Nat.eqb_eq;tauto).
  assert(hvs:length vs=length(cv_lparams former))by(apply Nat.eqb_eq;tauto).
  assert(hlevels:cv_lparams ctor=cv_lparams former)by(apply names_equal;tauto).
  assert(hzero:caps_etaFields caps=0)by(exact(no_slots env tables T(caps_etaFields caps)(proj2 hguard))).
  destruct(metadata T former caps hT heta hreserved hzero)as[hu[hup hm]].
  rewrite hname in hm;destruct(hm ctor np nf hc)as[hnp[hnf[ds hsig]]];subst nf.
  rewrite Nat.add_0_r in hlen.
  apply bind_ok in hr as[ul[hul hr]];destruct ul;[|discriminate].
  unfold liftFueled in hul;destruct(UniverseCompare.isEquivList us vs)as[[|]|]eqn:heq;try discriminate.
  apply bind_ok in hr as[ps[hps hr]];destruct ps;[|discriminate].
  rewrite <-hnp,firstn_all2 in hps by lia.
  pose proof(SourceQuick.applications env model phi d(getAppArgs a)(getAppArgs wtb)(EConst T us)(EConst T vs)
    (SourceQuick.list_calls env model phi r equal d _ _ hps)(SourceDefEq.constant env model phi d T us vs heq))as htypes.
  assert(hnot:forall A B,wtb<>EForall A B)by(intros A B he;rewrite he in ht;discriminate).
  intros gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hnea hneb.
  destruct(SourceUnitCertificate.io_normal_mem env model phi mode fuel io normal d b tb wtb hib hnb hnot hfb)
    as[hft[hsubt hmb]].
  destruct(hmb gamma rho hcb hs hgb hwb hneb)as[hwtb[htb hmemB]].
  assert(hreada:readAt d a=mkAppN(EConst c us)(map(readAt d)(getAppArgs a))).
  { rewrite <-(mkAppN_getApp a)at 1;rewrite SourceSpines.reading,ha;reflexivity. }
  assert(hreadt:readAt d wtb=mkAppN(EConst T vs)(map(readAt d)(getAppArgs wtb))).
  { rewrite <-(mkAppN_getApp wtb)at 1;rewrite SourceSpines.reading,ht;reflexivity. }
  rewrite hreada in hwa,hnea.
  destruct(NullaryConstructorTyping.member env model c ctor np T former caps ds hc hT hlevels hsig phi rho us
    (map(readAt d)(getAppArgs a))ltac:(rewrite length_map;exact hlen)hwa hnea)as[hwaT[hta hmemA]].
  assert(hrel:interp cv env phi rho(mkAppN(EConst T us)(map(readAt d)(getAppArgs a)))=
    interp cv env phi rho(readAt d wtb)).
  { rewrite <-(mkAppN_getApp wtb),ht in hft,hwtb,htb,hsubt|-*.
    assert(hra:readAt d(mkAppN(EConst T us)(getAppArgs a))=mkAppN(EConst T us)(map(readAt d)(getAppArgs a))).
    { rewrite SourceSpines.reading;reflexivity. }
    rewrite <-hra in hwaT,hta|-*.
    exact(htypes gamma rho(rehead_frame a c us T us d ha hfa)hft
      (ctx_sub cv env phi d gamma a _ (rehead_leaves a T us)hca)
      (ctx_sub cv env phi d gamma b _ hsubt hcb)hs
      (leaves_gr_sub cv env phi d a _ rho(rehead_leaves a T us)hga)
      (leaves_gr_sub cv env phi d b _ rho hsubt hgb)hwaT hwtb(IsTy_ne_pt hta)(IsTy_ne_pt htb)). }
  rewrite hrel in hmemA;rewrite hreada.
  rewrite hreadt in htb,hmemA,hmemB.
  repeat rewrite SpineModel.interp_apps in hmemA.
  rewrite SpineModel.interp_apps in htb,hmemB;cbn[interp]in htb,hmemA,hmemB;
    rewrite hT in htb,hmemA,hmemB;cbn[toConstantVal]in htb,hmemA,hmemB.
  rewrite SpineModel.interp_apps;cbn[interp].
  exact(units T former caps hT hu hreserved(Level_substFn phi(cv_lparams former)vs)
    (map(interp cv env phi rho)(map(readAt d)(getAppArgs wtb)))
    ltac:(repeat rewrite length_map;rewrite hup;exact hwt)htb _ _ hmemA hmemB).
Qed.
End Soundness.
End SourceNullaryEta.
Print Assumptions SourceNullaryEta.sound.
