(** All nodes of the complete keyed positivity derivation have their
    actual ancestor bindings and exact parameter annotations. Every PosD
    case is proved, including cached root visits, group constructors and
    seeds; no node-context or crest-binding oracle is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings NestedPosDeriv
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourcePosTree SourceStackBindings SourceNodeBindingMotive SourceNodeBindingFields SourceNodeBindingFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeBindings.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Bindings.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(root:list Expr).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis root_depth:length root=hiAt ctx 0.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceClaims.Red env model phi d e w.
Theorem derived:forall j ts,PosD ops env ctx j ts->SourceNodeBindingMotive.Result ctx root j ts.
Proof.
  intros j ts deriv;induction deriv;cbn[SourceNodeBindingMotive.Result]in *.
  - intros;constructor.
  - apply(SourceNodeBindingFields.reduced env model phi ops ctx root normal prog dep e(EForall a b)ts H0).
    apply SourceNodeBindingFields.opened;assumption.
  - intros;constructor.
  - intros;constructor.
  - apply(SourceNodeBindingFields.reduced env model phi ops ctx root normal prog dep e w _ H0).
    exact(SourceNodeBindingFields.container ctx root root_depth prog prog dep w n us np grp ts
      (or_introl eq_refl)H8 H9 IHderiv).
  - apply(SourceNodeBindingFields.reduced env model phi ops ctx root normal prog dep e w _ H0).
    exact(SourceNodeBindingFields.container ctx root root_depth prog[]dep w n us np grp ts
      (or_intror eq_refl)H8 H9 IHderiv).
  - apply(SourceNodeBindingFrame.frame C M H env ctx cval root ops presentations cover syntax readings root_depth
      prog us ds grp cs ts);[exact H8|econstructor;eassumption|exact IHderiv].
  - intros;constructor.
  - intros size bound crests;apply SourceNodeBindingMotive.append.
    + destruct(crests cv nf crest(or_introl eq_refl)H1)as[framed known].
      rewrite Nat.add_0_r in IHderiv1.
      apply(IHderiv1(SourceStackBindings.vars ctx root prog)size bound known framed).
      * rewrite <-size,SourceStackBindings.depth by exact root_depth;lia.
      * rewrite <-(SourceStackBindings.depth ctx root prog root_depth);apply firstn_all.
    + apply(IHderiv2 size bound);intros cv' nf' crest' member run;apply(crests cv' nf' crest');[right;exact member|exact run].
  - intros;constructor.
  - replace(base+S j)with(S(base+j))in IHderiv2 by lia.
    apply(SourceNodeBindingFields.telescope ctx root root_depth prog(base+j)a b ts rest IHderiv1 IHderiv2).
  - intros bound known;apply SourceNodeBindingMotive.node.
    + unfold SourceNodeBindingMotive.Node;cbn[SourcePosTree.ancestor SourcePosTree.key keyArgs].
      rewrite SourceStackBindings.empty;exact(conj bound known).
    + apply IHderiv;rewrite SourceStackBindings.empty;try assumption.
      apply Forall_forall;intros e member;apply(SourceVariableBindings.known_frame root e).
      * intros i ty found;destruct(bound i(EFVar i ty)found)as[actual[equal[frame _]]];inversion equal;subst;exact frame.
      * exact(proj1(Forall_forall _ _)known e member).
      * exact(proj1(H3 e member)).
Qed.
End Bindings.
End SourceNodeBindings.
Print Assumptions SourceNodeBindings.derived.
