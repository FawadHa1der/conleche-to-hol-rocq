(** Structure eta requires a value equation only for actually enabled
    projection slots. This retains the full source certificate conclusion;
    the towerSlotsAll hypothesis is the exact executed source guard. Fully
    installed eta values imply this interface. Temporary constructor stages
    may also derive it before new projection tables become visible. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockInstall BlockPositivity
  MajorPreparation OpenTyping SourceFrame SourceContext SourceClaims SourceSpines SourceQuick SourceComparisonValues
  CoreReduction CoreKnot CoreCertificates SourceUnitCertificate SourceNullaryEta SourceProjectionTypes SourceEtaValues SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceActiveEta.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame SourceContext CoreReduction CoreKnot.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Definition Values(env:Env)(cval:Name->(Name->nat)->V):Prop:=forall T former caps c ctor np nf,
  Env_find env T=Some(CIInd former caps)->Env_find env c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->Name_mem T reservedBasisNames=false->Name_mem c reservedBasisNames=false->
  cv_lparams ctor=cv_lparams former->MajorPreparation.towerSlotsAll env T(caps_etaFields caps)=true->forall phi us vs xs ps major,
  length us=length(cv_lparams ctor)->length vs=length(cv_lparams former)->
  UniverseCompare.isEquivList us vs=Some true->length xs=np+nf->length ps=caps_etaParams caps->
  SpineModel.Slots(SourceProjectionTypes.head cval env phi c us)xs->
  SpineModel.Slots(SourceProjectionTypes.head cval env phi T vs)ps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head cval env phi T vs)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head cval env phi T vs)ps->
  SpineModel.apps(SourceProjectionTypes.head cval env phi c us)xs<>pt->major<>pt->
  Forall2 SourceComparisonValues.WeakEq(firstn(caps_etaParams caps)xs)ps->
  Forall2 SourceComparisonValues.WeakEq(skipn(caps_etaParams caps)xs)
    (map(fun i=>field(S i)major)(seq 0(caps_etaFields caps)))->
  SpineModel.apps(SourceProjectionTypes.head cval env phi c us)xs=major.
Theorem of_full:forall env cval,SourceEtaValues.Holds env cval->Values env cval.
Proof.
  intros env cval old T former caps c ctor np nf hf hc heta hname hn hn' hl hs.
  exact(old T former caps c ctor np nf hf hc heta hname hn hn' hl).
Qed.
End Values.
Section Certificate.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation r:=(pureKnot mode fuel).
Hypothesis eta:Values env cv.
Hypothesis io:forall d e T,inferIO r env d e=ret T->SourceClaims.IO env model phi d e T.
Hypothesis normal:forall d e nf,whnf r env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis equal:forall d a b,defeq r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem sound:forall d a b,CoreCertificates.structEtaCert r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Proof.
  intros d a b hr;unfold CoreCertificates.structEtaCert in hr;destruct(CoreCertificates.etaCtorShape env a);[|discriminate].
  apply bind_ok in hr as[tb[hib hr]];apply bind_ok in hr as[wtb[hnb hr]];unfold CoreCertificates.structEtaCertWith in hr.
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
  assert(hresT:Name_mem T reservedBasisNames=false)by(apply negb_true_iff;tauto).
  assert(hresC:Name_mem c reservedBasisNames=false)by(apply negb_true_iff;tauto).
  assert(hwt:length(getAppArgs wtb)=caps_etaParams caps)by(apply Nat.eqb_eq;tauto).
  assert(hvs:length vs=length(cv_lparams former))by(apply Nat.eqb_eq;tauto).
  assert(hlevels:cv_lparams ctor=cv_lparams former)by(apply SourceNullaryEta.names_equal;tauto).
  assert(hslots:MajorPreparation.towerSlotsAll env T(caps_etaFields caps)=true)by tauto.
  apply bind_ok in hr as[ul[hul hr]];destruct ul;[|discriminate].
  unfold liftFueled in hul;destruct(UniverseCompare.isEquivList us vs)as[[|]|]eqn:heq;try discriminate.
  apply bind_ok in hr as[ps[hps hr]];destruct ps;[|discriminate].
  pose proof(SourceQuick.list_calls env model phi r equal d _ _ hps)as hparams.
  pose proof(SourceQuick.list_calls env model phi r equal d _ _ hr)as hfields.
  assert(hnot:forall A B,wtb<>EForall A B)by(intros A B he;rewrite he in ht;discriminate).
  intros gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hnea hneb.
  destruct(SourceUnitCertificate.io_normal_mem env model phi mode fuel io normal d b tb wtb hib hnb hnot hfb)
    as[hft[hsubt hmb]].
  destruct(hmb gamma rho hcb hs hgb hwb hneb)as[hwtb[htb hmemB]].
  pose proof(SourceComparisonValues.ready env model phi d gamma rho a hfa hca hga hwa)as hreadyA.
  pose proof(SourceComparisonValues.ready env model phi d gamma rho b hfb hcb hgb hwb)as hreadyB.
  pose proof(SourceComparisonValues.ready env model phi d gamma rho wtb hft
    (ctx_sub cv env phi d gamma b wtb hsubt hcb)(leaves_gr_sub cv env phi d b wtb rho hsubt hgb)hwtb)as hreadyT.
  pose proof(SourceComparisonValues.args env model phi d gamma rho a hreadyA)as hargsA.
  pose proof(SourceComparisonValues.args env model phi d gamma rho wtb hreadyT)as hargsT.
  pose proof(SourceComparisonValues.compared env model phi d gamma rho _ _ hs hparams
    (SourceComparisonValues.first env model phi d gamma rho _ _ hargsA)hargsT)as hparamVals.
  pose proof(SourceComparisonValues.compared env model phi d gamma rho _ _ hs hfields
    (SourceComparisonValues.rest env model phi d gamma rho _ _ hargsA)
    (SourceComparisonValues.projections env model phi d gamma rho T b _ hreadyB hslots))as hfieldVals.
  rewrite <-firstn_map in hparamVals;rewrite <-skipn_map,SourceComparisonValues.projection_values in hfieldVals.
  assert(hreada:readAt d a=mkAppN(EConst c us)(map(readAt d)(getAppArgs a))).
  { rewrite <-(mkAppN_getApp a)at 1;rewrite SourceSpines.reading,ha;reflexivity. }
  assert(hreadt:readAt d wtb=mkAppN(EConst T vs)(map(readAt d)(getAppArgs wtb))).
  { rewrite <-(mkAppN_getApp wtb)at 1;rewrite SourceSpines.reading,ht;reflexivity. }
  rewrite hreada in hwa;destruct(SpineModel.wellDenoted_spine_inv cv env phi _ _ _ hwa)as[hwhead[_ hctorSlots]].
  destruct hwhead as[ci[hci hus]];rewrite hc in hci;inversion hci;subst ci;cbn[toConstantVal]in hus.
  rewrite hreadt in hwtb;destruct(SpineModel.wellDenoted_spine_inv cv env phi _ _ _ hwtb)as[_[_ hformerSlots]].
  rewrite SourceProjectionTypes.head_rho,map_map in hctorSlots,hformerSlots.
  rewrite hreada,SpineModel.interp_apps,SourceProjectionTypes.head_rho,map_map in hnea|-*.
  rewrite hreadt,SpineModel.interp_apps,SourceProjectionTypes.head_rho,map_map in htb,hmemB.
  exact(eta T former caps c ctor np nf hT hc heta hname hresT hresC hlevels hslots phi us vs
    (map(fun x=>interp cv env phi rho(readAt d x))(getAppArgs a))
    (map(fun x=>interp cv env phi rho(readAt d x))(getAppArgs wtb))
    (interp cv env phi rho(readAt d b))hus hvs heq ltac:(rewrite length_map;exact hlen)ltac:(rewrite length_map;exact hwt)
    hctorSlots hformerSlots htb hmemB hnea hneb hparamVals hfieldVals).
Qed.
End Certificate.
End SourceActiveEta.
Print Assumptions SourceActiveEta.sound.
