(** Every node reached by the full keyed positivity derivation has a
    satisfying actual ancestor context at the concrete read-back valuation.
    Fresh, cached, constructor, telescope and seed cases are all covered. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings NestedPosDeriv
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourcePosTree SourceStackBindings SourceNodeBindingMotive SourceNodeContextMotive SourceNodeContextFields SourceNodeContextRowsFrame
  CoreReduction CoreKnot GeneratedPrefixClosed SourceNodeReadback SourceNodeValuation StoredFormerSignature StoredFormerLevels.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContexts.
Import BlockInstallation BlockPositivity NestedPositivity CoreReduction CoreKnot.
Section Bindings.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Hypothesis prefix_count:ctxNumParams ctx<=length xs.
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Hypothesis root_ready:SourceNodeContextMotive.Ready cval env phi ctx root trueVal[].
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis root_depth:length root=hiAt ctx 0.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceClaims.Red env model phi d e w.
Theorem derived:forall j ts,PosD ops env ctx j ts->SourceNodeContextMotive.Result cval env phi ctx root trueVal j ts.
Proof.
  intros j ts deriv;induction deriv;cbn[SourceNodeContextMotive.Result]in *.
  - intros;constructor.
  - apply(SourceNodeContextFields.reduced env model phi ops ctx root trueVal normal prog dep e(EForall a b)ts H0).
    apply SourceNodeContextFields.opened;assumption.
  - intros;constructor.
  - intros;constructor.
  - apply(SourceNodeContextFields.reduced env model phi ops ctx root trueVal normal prog dep e w _ H0).
    exact(SourceNodeContextFields.container env model phi ctx root trueVal root_ready root_depth prog prog dep w n us np grp ts
      (or_introl eq_refl)H8 H9 IHderiv).
  - apply(SourceNodeContextFields.reduced env model phi ops ctx root trueVal normal prog dep e w _ H0).
    exact(SourceNodeContextFields.container env model phi ctx root trueVal root_ready root_depth prog[]dep w n us np grp ts
      (or_intror eq_refl)H8 H9 IHderiv).
  - apply(SourceNodeContextRowsFrame.frame C M H env model phi mode ctx base xs root prefix_count parameters infer_calls defeq_calls eager_calls presentations cover signatures levels syntax readings root_depth fuel
      prog us ds grp cs ts);[exact H8|econstructor;eassumption|exact IHderiv].
  - intros;constructor.
  - intros ready size bound crests;apply SourceNodeContextMotive.append.
    + destruct(crests cv nf crest(or_introl eq_refl)H1)as[framed known].
      rewrite Nat.add_0_r in IHderiv1.
      apply(IHderiv1 ready(SourceStackBindings.vars ctx root prog)size bound known framed).
      * rewrite <-size,SourceStackBindings.depth by exact root_depth;lia.
      * rewrite <-(SourceStackBindings.depth ctx root prog root_depth);apply firstn_all.
    + apply(IHderiv2 ready size bound);intros cv' nf' crest' member run;apply(crests cv' nf' crest');[right;exact member|exact run].
  - intros;constructor.
  - replace(base0+S j)with(S(base0+j))in IHderiv2 by lia.
    apply(SourceNodeContextFields.telescope env model phi ctx root trueVal root_depth prog(base0+j)a b ts rest IHderiv1 IHderiv2).
  - intros ready bound known;apply SourceNodeContextMotive.node;[exact ready|].
    apply IHderiv;[exact ready| | | ];rewrite SourceStackBindings.empty;try assumption.
    apply Forall_forall;intros e member;apply(SourceVariableBindings.known_frame root e).
    + intros i ty found;destruct(bound i(EFVar i ty)found)as[actual[equal[frame _]]];inversion equal;subst;exact frame.
    + exact(proj1(Forall_forall _ _)known e member).
    + exact(proj1(H3 e member)).
Qed.
End Bindings.
End SourceNodeContexts.
Print Assumptions SourceNodeContexts.derived.
