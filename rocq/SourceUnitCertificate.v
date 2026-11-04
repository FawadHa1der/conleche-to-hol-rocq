(** The actual source unitlike comparison certificate. Hereditary IO
    membership is recovered using proved Pi rigidity of the actual pure
    knot; semantic Sound for arbitrary callbacks does not imply that fact.
    UnitTypes is a static interpreted-type property, constructed for new
    formers by NamedUnitlikeFormer, not a DefEq conclusion premise. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenTyping
  SourceFrame SourceContext SourceClaims IOGrade SourceIO SpineModel FlatPosMono CoreCertificates CoreReduction CoreKnot CoreRigid.
Import ListNotations.
Unset Implicit Arguments.
Module SourceUnitCertificate.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame SourceContext CoreReduction CoreKnot.
Section Types.
Context{V:Type}{ST:SetTheory V}.
Definition UnitTypes(env:Env)(cval:Name->(Name->nat)->V):Prop:=forall name cv caps,
  Env_find env name=Some(CIInd cv caps)->caps_unitlike caps=true->Name_mem name reservedBasisNames=false->
  forall phi args,length args=caps_unitParams caps->IsTy(SpineModel.apps(cval name phi)args)->forall x y,
  x ∈ˢ SpineModel.apps(cval name phi)args->y ∈ˢ SpineModel.apps(cval name phi)args->x=y.
End Types.
Lemma close_nonpi:forall e,(forall A B,e<>EForall A B)->forall d A B,readAt d e<>EForall A B.
Proof. intros e he d A B;destruct e;try discriminate;exfalso;apply(he e1 e2);reflexivity. Qed.
Lemma final_nonpi:forall r env d a b,
  (match b with EForall _ _=>ret false|_=>defeq r env d a b end)=ret true->
  (forall A B,b<>EForall A B) /\defeq r env d a b=ret true.
Proof. intros r env d a b hr;destruct b;try discriminate;split;try(intros;discriminate);exact hr. Qed.
Section Certificate.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation r:=(pureKnot mode fuel).
Hypothesis io:forall d e T,inferIO r env d e=ret T->SourceClaims.IO env model phi d e T.
Hypothesis normal:forall d e nf,whnf r env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis equal:forall d a b,defeq r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis unit_types:UnitTypes env cv.
Lemma io_normal_mem:forall d e T nf,inferIO r env d e=ret T->whnf r env d T=ret nf->
  (forall A B,nf<>EForall A B)->Frame d e->Frame d nf /\LeavesSub nf e /\
  forall gamma rho,CtxOkS cv env phi d gamma e->Sat cv env phi gamma rho->LeavesGr cv env phi d e rho->
  WellDenoted cv env phi rho(readAt d e)->interp cv env phi rho(readAt d e)<>pt->
  IOGrade.IOMem cv env phi(readAt d nf)rho(interp cv env phi rho(readAt d e)).
Proof.
  intros d e T nf hi hn hnp hf;destruct(io d e T hi hf)as[hT[hsub hsem]].
  destruct(normal d T nf hn hT)as[hnf[hsubnf hred]].
  split;[exact hnf|split;[eapply leaves_sub_trans;eassumption|]].
  intros gamma rho hc hs hg hw hne.
  pose proof(ctx_sub cv env phi d gamma e T hsub hc)as hcT.
  pose proof(leaves_gr_sub cv env phi d e T rho hsub hg)as hgT.
  pose proof(SourceIO.rel_red env model phi d T nf gamma rho _ (normal d T nf hn)hT
    ltac:(intros A B he;subst T;exact(CoreRigid.whnf_forall mode fuel env d A B nf hn))
    hcT hs hgT(proj1(hsem gamma rho hc hs hg hw)))as hr.
  destruct(@IOGrade.rel_non_pi V ST cv env phi(readAt d nf)rho _ (close_nonpi nf hnp d)hr)as[hp|hm];[contradiction|exact hm].
Qed.
Theorem sound:forall d a b,CoreCertificates.structUnitCert r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Proof.
  intros d a b hr;unfold CoreCertificates.structUnitCert in hr.
  apply bind_ok in hr as[ta[hia hr]];apply bind_ok in hr as[wta[hna hr]].
  destruct(getAppFn wta)as[i|i ty|u|name us|f x|A x|A x|A x y|lit|sn idx sub]eqn:hh;try discriminate.
  destruct(Env_find env name)as[ci|]eqn:hc;[|discriminate];destruct ci as[cva|cva value hint|cva|cva caps|cva np nf|cva mi rp rules];try discriminate.
  destruct(caps_unitlike caps&&negb(Name_mem name reservedBasisNames)&&(length(getAppArgs wta)=?caps_unitParams caps)&&
    (length us=?length(cv_lparams cva)))eqn:hguard;[|discriminate].
  apply bind_ok in hr as[tb[hib hr]];apply bind_ok in hr as[wtb[hnb hr]].
  destruct(final_nonpi _ _ _ _ _ hr)as[hnotb heq].
  assert(hnota:forall A B,wta<>EForall A B)by(intros A B he;rewrite he in hh;discriminate).
  intros gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hnea hneb.
  destruct(io_normal_mem _ _ _ _ hia hna hnota hfa)as[hfta[hsuba hma]].
  destruct(io_normal_mem _ _ _ _ hib hnb hnotb hfb)as[hftb[hsubb hmb]].
  destruct(hma gamma rho hca hs hga hwa hnea)as[hwaT[hta hmemA]].
  destruct(hmb gamma rho hcb hs hgb hwb hneb)as[hwbT[htb hmemB]].
  pose proof(equal d wta wtb heq gamma rho hfta hftb
    (ctx_sub cv env phi d gamma a wta hsuba hca)(ctx_sub cv env phi d gamma b wtb hsubb hcb)hs
    (leaves_gr_sub cv env phi d a wta rho hsuba hga)(leaves_gr_sub cv env phi d b wtb rho hsubb hgb)
    hwaT hwbT(IsTy_ne_pt hta)(IsTy_ne_pt htb))as htypes.
  rewrite <-htypes in hmemB.
  assert(hread:readAt d wta=mkAppN(EConst name us)(map(readAt d)(getAppArgs wta))).
  { unfold readAt;rewrite <-(mkAppN_getApp wta)at 1;rewrite FlatPositivityMono.closeN_mkAppN,hh;reflexivity. }
  repeat rewrite andb_true_iff in hguard;destruct hguard as[[[hu hn]hargs]hlevels];apply negb_true_iff in hn;apply Nat.eqb_eq in hargs,hlevels.
  rewrite hread in hta,hmemA,hmemB.
  rewrite SpineModel.interp_apps in hta,hmemA,hmemB;cbn[interp]in hta,hmemA,hmemB;
    rewrite hc in hta,hmemA,hmemB;cbn[toConstantVal]in hta,hmemA,hmemB.
  exact(unit_types name cva caps hc hu hn (Level_substFn phi(cv_lparams cva)us)
    (map(interp cv env phi rho)(map(readAt d)(getAppArgs wta)))
    ltac:(repeat rewrite length_map;exact hargs)hta _ _ hmemA hmemB).
Qed.
End Certificate.
End SourceUnitCertificate.
Print Assumptions SourceUnitCertificate.sound.
