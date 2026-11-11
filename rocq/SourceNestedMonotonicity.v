(** Full mutual keyed positivity monotonicity. Every source constructor
    of PosD is covered, including fresh and cached nested groups. The
    container comparison is proved from recorded LFP clauses and the
    recursive telescope cases; no container monotonicity oracle remains.
    The explicit TupleExt/TreeMeta metatheory is the same used by stored
    least-fixed-point group comparison. Accessibility is a separate proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims NestedPosDeriv
  NestedMonoMotive NestedFrameMotive NestedFieldMono NestedTelescopeMono NestedRootRestriction
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourceNestedFrameCase SourceNestedContainerCase.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedMonotonicity.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot NestedPositivity.
Section Monotonicity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx).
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
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Definition Result j:=match j with
  |field prog d kb e kind nf=>NestedMonoMotive.Field env model phi ctx prog d e nf
  |tele prog base nf j cur kinds fields res=>NestedMonoMotive.Telescope env model phi ctx prog(base+j)cur fields
  |ctors prog hi us ds names holes cs=>NestedMonoMotive.Rows env model phi ops ctx prog hi us ds names holes cs
  |frame prog us ds grp=>NestedFrameMotive.Frame C M H env model phi ctx prog us ds grp
  |seed key=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j.
Proof.
  intros j trees deriv;induction deriv;cbn[Result]in *.
  - exact(NestedFieldMono.constant env model phi ops ctx normal prog dep e w H0 H1).
  - exact(NestedFieldMono.pi env model phi ops ctx normal prog dep kb e a b kind nb ts H0 H2 deriv IHderiv).
  - eapply(NestedFieldMono.hole env model phi ops ctx normal prog dep e w i ty
      (mkNestHole(mkNestKey(nth(i-ctxNumParams ctx)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx))(ctxNumParams ctx))).
    + exact H0.
    + exact H2.
    + apply NestedRootRestriction.root;assumption.
    + cbn[holeKey keyName keyArgs];destruct root as[params[bound arity]].
      rewrite params,arity by(unfold hiAt in H4;lia);lia.
    + exact H6.
  - eapply(NestedFieldMono.hole env model phi ops ctx normal prog dep e w i ty h).
    + exact H0.
    + exact H2.
    + apply NestedRootRestriction.active;assumption.
    + lia.
    + exact H6.
  - apply(SourceNestedContainerCase.branch C M H env model phi ops ctx presentations cover signatures syntax readings levels normal
      prog prog dep e w n us np ni(hiAt ctx(length prog))cty grp ts
      (or_introl eq_refl)H0 H2 H5 H7 H9 H10).
    + destruct grp as[|[name annotation]rest];[discriminate|cbn[hd_error]in H11;inversion H11;subst;left;reflexivity].
    + exact deriv.
    + exact IHderiv.
  - exact(SourceNestedContainerCase.branch C M H env model phi ops ctx presentations cover signatures syntax readings levels normal
      prog[]dep e w n us np ni(hiAt ctx(length prog))cty grp ts
      (or_intror eq_refl)H0 H2 H5 H7 H9 H10 H11 deriv IHderiv).
  - apply(SourceNestedFrameCase.frame C M H TupleExt TreeMeta env model phi mode fuel ctx
      (StoredContainerCoverage.find_matches env ctx blocks cover)infer_calls defeq_calls eager_calls sort normal
      prog us ds grp cs ts H3 H8 H9 deriv IHderiv).
  - apply NestedMonoMotive.nil.
  - eapply NestedMonoMotive.cons;[exact H0|exact H1|exact H2|exact H3|exact deriv1|exact H4|exact H5|exact H6| |exact IHderiv2].
    rewrite Nat.add_0_r in IHderiv1;exact IHderiv1.
  - apply NestedTelescopeMono.nil.
  - replace(base+S j)with(S(base+j))in IHderiv2 by lia.
    exact(NestedTelescopeMono.cons env model phi ops ctx normal prog(base+j)a b kind nd nds ts deriv1 IHderiv1 IHderiv2).
  - exact I.
Qed.
End Monotonicity.
End SourceNestedMonotonicity.
Print Assumptions SourceNestedMonotonicity.derived.
