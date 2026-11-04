(** Actual field universe comparisons bound the entire dependent
    telescope, including prefixes whose remaining telescope is empty.
    Bounds are proved structurally, rather than inferred vacuously from
    complete fitting argument lists. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatTeleAcc TupleTower
  SourceFrame SourceContext SourceClaims SourceFull ParameterContextBridge CheckedZeroDomains SingletonFieldChecks.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedUniverseDomains.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem opened_bound:forall n e dep fvs tail,openPisAtFvars n e dep=Some(fvs,tail)->forall gamma rho w,
  ParameterContextBridge.FramedType cval env phi gamma dep e->Sat cval env phi gamma rho->
  (forall j fv,nth_error fvs j=Some fv->exists ty u,
    opInfer ops env(dep+j)(fvarTypeD fv)=ret ty /\opEnsureSort ops env(dep+j)ty=ret u /\Level_eval phi u<=w)->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))).
Proof.
  induction n;intros e dep fvs tail ho gamma rho w ht hs hchecks.
  - cbn[openPisAtFvars]in ho;inversion ho;exact I.
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate;
      destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs rest]|]eqn:hh;try discriminate;
      inversion ho;subst fvs tail.
    destruct(ParameterContextBridge.domain cval env phi gamma dep e1 e2 ht)as[hframe[hctx hsem]].
    destruct(hchecks 0(EFVar dep e1)eq_refl)as[ty[u[hi[hu hle]]]];rewrite Nat.add_0_r in hi,hu;cbn[fvarTypeD]in hi.
    destruct(hsem rho hs)as[hgr[hw hty]].
    destruct(SourceFull.type_in_sort env model phi dep e1 ty u gamma rho(infer _ _ _ hi)(sort _ _ _ hu)hframe hctx hs hgr)as[hw' hm].
    cbn[map fvarTypeD FlatTelescopeAccessibility.readFields TupleTowers.teleOfFields TupleTowers.BoundS];split.
    + exact(@P.tg_mono V C M H w(Level_eval phi u)(interp cval env phi rho(readAt dep e1))hle(@mem_univ_of_mem_typeU V ST _ _ hm)).
    + intros x hx;apply(IHn _ _ _ _ hh(readAt dep e1::gamma)(push x rho)w).
      * exact(ParameterContextBridge.open_equal cval env phi gamma dep e1 e1 e2 ht ltac:(intros;reflexivity)).
      * apply Sat_cons;repeat split;assumption.
      * intros j fv hj;destruct(hchecks(S j)fv hj)as[t[v[h1[h2 h3]]]];exists t,v;
          replace(S dep+j)with(dep+S j)by lia;auto.
Qed.
Theorem checked:forall n e dep fvs tail gamma rho s idxArgs sorts large,
  openPisAtFvars n e dep=Some(fvs,tail)->ParameterContextBridge.FramedType cval env phi gamma dep e->
  Sat cval env phi gamma rho->checkStructFieldSortsI ops env(InductiveBlocks.levelIsProp s)large s dep fvs idxArgs n=ret sorts->
  Level_eval phi s<>0->
  TupleTowers.BoundS C M(Level_eval phi s)(TupleTowers.teleOfFields C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))).
Proof.
  intros n e dep fvs tail gamma rho s idxArgs sorts large ho ht hs hr hn.
  assert(hprop:InductiveBlocks.levelIsProp s=false).
  { destruct(InductiveBlocks.levelIsProp s)eqn:hb;[exfalso;exact(hn(SingletonFieldChecks.prop_level s hb phi))|reflexivity]. }
  rewrite hprop in hr;destruct(CheckedZeroDomains.fields ops env large s dep fvs idxArgs n sorts hr)as[hlen hfields].
  apply(opened_bound n e dep fvs tail ho gamma rho(Level_eval phi s)ht hs).
  intros j fv hj;assert(hj':j<n).
  { rewrite <-(proj1(openPisAtFvars_vars _ _ _ _ _ ho));apply nth_error_Some;rewrite hj;discriminate. }
  destruct(hfields j(nth j sorts LZero)ltac:(apply nth_error_nth';lia))as[fv'[ty[hfv[hinf[hsort hle]]]]].
  rewrite hj in hfv;inversion hfv;subst fv';exists ty,(nth j sorts LZero);split;[exact hinf|split;[exact hsort|exact(UniverseCompare.leq_sound _ _ hle phi)]].
Qed.
End Checked.
End CheckedUniverseDomains.
Print Assumptions CheckedUniverseDomains.checked.
