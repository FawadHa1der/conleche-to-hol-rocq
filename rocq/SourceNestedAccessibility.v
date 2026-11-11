(** Full mutual accessibility of the exact keyed positivity derivation.
    Fresh and cached container cases are derived from the actual recorded
    LFP constructor rows. Finite support bounds retain every parameter
    position, including parameters mentioned only in annotations.
    TupleExt, TreeMeta and OccChoice remain explicit metatheory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims NestedPosDeriv
  NestedAccMotive NestedFrameAccessibility NestedFieldAcc NestedPiAcc NestedTelescopeAcc NestedAccRows NestedRootRestriction HoleAcc
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourceNestedFrameAccCase SourceNestedContainerAccCase.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedAccessibility.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot NestedPositivity.
Section Monotonicity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))(OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx)(payload:nat).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation ops:=(opsAt mode fuel).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->forall m,m<StoredLfpDatum.members datum->forall cv caps,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->forall psi,
  cval(StoredLfpDatum.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=cval(StoredLfpDatum.member datum m)psi.
Hypothesis root:RootOk ctx.
Hypothesis context_level:Level_eval phi(ctxSort ctx)=payload.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Definition Result j:=match j with
  |field prog d kb e kind nf=>NestedAccMotive.Field C M H env model phi ctx payload prog d e nf
  |tele prog base nf j cur kinds fields res=>NestedTelescopeAcc.Telescope C M H env model phi ctx payload prog(base+j)cur fields
  |ctors prog hi us ds names holes cs=>NestedAccRows.Rows C M H env model phi ops ctx payload prog hi us ds names holes cs
  |frame prog us ds grp=>NestedFrameAccessibility.Frame C M H env model phi ctx payload prog us ds grp
  |seed key=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result]in *.
  - exact(NestedFieldAcc.constant C M H env model phi ops ctx payload normal prog dep e w H0 H1).
  - exact(NestedPiAcc.pi C M H env model phi ops ctx payload normal OccChoice prog dep kb e a b kind nb ts H0 H2 deriv IHderiv).
  - eapply(NestedFieldAcc.hole C M H env model phi ops ctx payload normal prog dep e w i ty
      (mkNestHole(mkNestKey(nth(i-ctxNumParams ctx)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx))(ctxNumParams ctx))).
    + exact H0.
    + exact H2.
    + apply NestedRootRestriction.root;assumption.
    + cbn[holeKey keyName keyArgs];destruct root as[params[bound arity]].
      rewrite params,arity by(unfold hiAt in H4;lia);lia.
    + exact H6.
  - eapply(NestedFieldAcc.hole C M H env model phi ops ctx payload normal prog dep e w i ty h).
    + exact H0.
    + exact H2.
    + apply NestedRootRestriction.active;assumption.
    + lia.
    + exact H6.
  - apply(SourceNestedContainerAccCase.branch C M H env model phi ops ctx payload presentations cover signatures syntax readings levels normal
      prog prog dep e w n us np ni(hiAt ctx(length prog))cty grp ts
      (or_introl eq_refl)H0 H2 H5 H7 H9 H10).
    + destruct grp as[|[name annotation]rest];[discriminate|cbn[hd_error]in H11;inversion H11;subst;left;reflexivity].
    + exact deriv.
    + exact IHderiv.
  - exact(SourceNestedContainerAccCase.branch C M H env model phi ops ctx payload presentations cover signatures syntax readings levels normal
      prog[]dep e w n us np ni(hiAt ctx(length prog))cty grp ts
      (or_intror eq_refl)H0 H2 H5 H7 H9 H10 H11 deriv IHderiv).
  - apply(SourceNestedFrameAccCase.frame C M H TupleExt TreeMeta OccChoice env model phi mode fuel ctx payload context_level
      (StoredContainerCoverage.find_matches env ctx blocks cover)infer_calls defeq_calls eager_calls sort normal
      prog us ds grp cs ts H3 H8 H9 deriv IHderiv).
  - apply NestedAccRows.nil.
  - eapply NestedAccRows.cons;[exact H0|exact H1|exact H2|exact H3|exact deriv1|exact H4|exact H5|exact H6| |exact IHderiv2].
    rewrite Nat.add_0_r in IHderiv1;exact IHderiv1.
  - apply NestedTelescopeAcc.nil.
  - replace(base+S j)with(S(base+j))in IHderiv2 by lia.
    exact(NestedTelescopeAcc.cons C M H env model phi ops ctx payload normal prog(base+j)a b kind nd nds ts deriv1 IHderiv1 IHderiv2).
  - exact I.
Qed.
End Monotonicity.
End SourceNestedAccessibility.
Print Assumptions SourceNestedAccessibility.derived.
