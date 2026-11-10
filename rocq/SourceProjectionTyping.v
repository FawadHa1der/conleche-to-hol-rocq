(** Actual projection inference follows from the static field-table value
    invariant. The infer-only branch uses actual Pi rigidity to recover
    ordinary membership after normalization to a former application. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics BlockInstall BlockPositivity
  MajorPreparation OpenTyping SourceFrame SourceContext SourceClaims SourceIO IOGrade
  CoreInference SourceSpines SourceProjectionFrames SourceProjectionSyntax SourceProjectionReading SourceProjectionTypes SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProjectionTyping.
Import BlockInstallation BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext.
Section Typing.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cv:=(em_cval model).
Hypothesis scoped:SourceProjectionFrames.Scoped env.
Hypothesis types:SourceProjectionTypes.Holds env cv.
Lemma typed:forall d sn i e te T rho,
  CoreInference.inferProjection env sn i e te=ret T->Frame d e->Frame d te->
  WellDenoted cv env phi rho(readAt d e)->IOGrade.IOMem cv env phi(readAt d te)rho(interp cv env phi rho(readAt d e))->
  WellDenoted cv env phi rho(readAt d(EProj sn i e)) /\
  IOGrade.IOMem cv env phi(readAt d T)rho(interp cv env phi rho(readAt d(EProj sn i e))).
Proof.
  intros d sn i e te T rho hr he ht hw[hwt[htt hm]].
  destruct(SourceProjectionSyntax.run _ _ _ _ _ _ hr)as[us[entry[hh[hp[ha[hu[hfire ->]]]]]]].
  assert(hargs:Forall(Frame d)(getAppArgs te)).
  { rewrite <-(mkAppN_getApp te)in ht;exact(proj2(proj1(SourceSpines.frame _ _ _)ht)). }
  assert(hread:readAt d te=mkAppN(EConst sn us)(map(readAt d)(getAppArgs te))).
  { rewrite <-(mkAppN_getApp te)at 1;rewrite SourceSpines.reading,hh;reflexivity. }
  rewrite hread in hwt,htt,hm.
  destruct(SpineModel.wellDenoted_spine_inv cv env phi _ _ _ hwt)as[hwhead[hwargs hslots]].
  rewrite SpineModel.interp_apps,SourceProjectionTypes.head_rho,map_map in htt,hm.
  rewrite SourceProjectionTypes.head_rho,map_map in hslots.
  destruct(types sn i entry hp phi us(map(fun a=>interp cv env phi rho(readAt d a))(getAppArgs te))
    (interp cv env phi rho(readAt d e))rho hu ltac:(rewrite length_map;exact ha)hfire hslots htt hm)
    as[hwbody[htbody hfield]].
  assert(hfree:hasFvar(pe_body entry)=false)by(exact(proj1(scoped sn i entry hp))).
  assert(hwargs':Forall(fun a=>WellDenoted cv env phi rho(readAt d a))(getAppArgs te)).
  { rewrite Forall_map in hwargs;exact hwargs. }
  split.
  - split;[exists entry;exact hp|exact hw].
  - split.
    + apply(proj2(SourceProjectionReading.denotation cv env phi entry us(getAppArgs te)e d rho hfree he hargs hw hwargs'));exact hwbody.
    + rewrite(SourceProjectionReading.reading cv env phi entry us(getAppArgs te)e d rho hfree he hargs);split;[exact htbody|exact hfield].
Qed.
Theorem full:forall d sn i e te te' T,
  CoreInference.inferProjection env sn i e te'=ret T->SourceClaims.Full env model phi d e te->
  SourceClaims.Red env model phi d te te'->SourceClaims.Full env model phi d(EProj sn i e)T.
Proof.
  intros d sn i e te te' T hr hi hn he;change(Frame d e)in he.
  destruct(hi he)as[ht[hsub hsem]];destruct(hn ht)as[ht'[hsub' hred]].
  assert(hsub'e:LeavesSub te' e)by(eapply leaves_sub_trans;eassumption).
  destruct(SourceProjectionSyntax.frames env scoped d sn i e te' T he ht' hsub'e hr)as[hT hleaves].
  split;[exact hT|split;[exact hleaves|intros gamma rho hc hs hg]].
  destruct(hsem gamma rho hc hs hg)as[hw[hty hm]].
  pose proof(SourceIO.mem_red env model phi d te te' gamma rho _ hn ht
    (ctx_sub cv env phi d gamma e te hsub hc)hs(leaves_gr_sub cv env phi d e te rho hsub hg)(conj(proj1 hty)(conj(proj2 hty)hm)))as hmem.
  destruct(typed d sn i e te' T rho hr he ht' hw hmem)as[hp[hwT[htT hv]]];exact(conj hp(conj(conj hwT htT)hv)).
Qed.
Context{PP:@ProjectionPoint V ST}.
Theorem io:forall d sn i e te te' T,
  CoreInference.inferProjection env sn i e te'=ret T->SourceClaims.IO env model phi d e te->
  SourceClaims.Red env model phi d te te'->
  (forall A B,te=EForall A B->te'=te)->SourceClaims.IO env model phi d(EProj sn i e)T.
Proof.
  intros d sn i e te te' T hr hi hn rigid he;change(Frame d e)in he.
  destruct(hi he)as[ht[hsub hsem]];destruct(hn ht)as[ht'[hsub' hred]].
  assert(hsub'e:LeavesSub te' e)by(eapply leaves_sub_trans;eassumption).
  destruct(SourceProjectionSyntax.frames env scoped d sn i e te' T he ht' hsub'e hr)as[hT hleaves].
  split;[exact hT|split;[exact hleaves|intros gamma rho hc hs hg hwproj]].
  destruct(classic_em(interp cv env phi rho(readAt d(EProj sn i e))=pt))as[hp|hp].
  - rewrite hp;apply IOGrade.open_point.
  - assert(hne:interp cv env phi rho(readAt d e)<>pt).
    { intro heq;apply hp;change(field(S i)(interp cv env phi rho(readAt d e))=pt);rewrite heq;apply field_pt. }
    assert(hw:WellDenoted cv env phi rho(readAt d e))by(exact(proj2 hwproj)).
    pose proof(SourceIO.rel_red env model phi d te te' gamma rho _ hn ht rigid
      (ctx_sub cv env phi d gamma e te hsub hc)hs(leaves_gr_sub cv env phi d e te rho hsub hg)
      (proj1(hsem gamma rho hc hs hg hw)))as hrel.
    assert(hnonpi:forall A B,readAt d te'<>EForall A B).
    { destruct(SourceProjectionSyntax.run _ _ _ _ _ _ hr)as[us[entry[hh rest]]].
      intros A B hpi;destruct te';try discriminate;cbn[readAt closeN]in hpi;try discriminate;discriminate hh. }
    destruct(@IOGrade.rel_non_pi V ST cv env phi _ rho _ hnonpi hrel)as[hp'|hm];[contradiction|].
    destruct(typed d sn i e te' T rho hr he ht' hw hm)as[_ hmem].
    apply IOGrade.open_of_mem;exact hmem.
Qed.
End Typing.
End SourceProjectionTyping.
Print Assumptions SourceProjectionTyping.full.

Print Assumptions SourceProjectionTyping.io.
