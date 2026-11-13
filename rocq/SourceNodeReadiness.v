(** All nodes of the complete keyed positivity derivation have their
    actual ancestor bindings and exact parameter annotations. Every PosD
    case is proved, including cached root visits, group constructors and
    seeds; no node-context or crest-binding oracle is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings NestedPosDeriv
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourcePosTree SourceStackBindings SourceNodeReadyMotive SourceNodeReadyFields SourceNodeReadyFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeReadiness.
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
Variable Ready:list NestHole->Prop.
Hypothesis root_ready:Ready[].
Hypothesis ready_frame:forall prog us ds grp ts,
  PosD ops env ctx(NestedPositivity.frame prog us ds grp)ts->Ready prog->
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root prog)))ds->
  Ready(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Hypothesis root_depth:length root=hiAt ctx 0.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceClaims.Red env model phi d e w.
Theorem derived:forall j ts,PosD ops env ctx j ts->SourceNodeReadyMotive.Result ctx root Ready j ts.
Proof.
  intros j ts deriv;induction deriv;cbn[SourceNodeReadyMotive.Result]in *.
  - intros;constructor.
  - apply(SourceNodeReadyFields.reduced env model phi ops ctx root Ready normal prog dep e(EForall a b)ts H0).
    apply SourceNodeReadyFields.opened;assumption.
  - intros;constructor.
  - intros;constructor.
  - apply(SourceNodeReadyFields.reduced env model phi ops ctx root Ready normal prog dep e w _ H0).
    exact(SourceNodeReadyFields.container ctx root Ready root_ready root_depth prog prog dep w n us np grp ts
      (or_introl eq_refl)H8 H9 IHderiv).
  - apply(SourceNodeReadyFields.reduced env model phi ops ctx root Ready normal prog dep e w _ H0).
    exact(SourceNodeReadyFields.container ctx root Ready root_ready root_depth prog[]dep w n us np grp ts
      (or_intror eq_refl)H8 H9 IHderiv).
  - apply(SourceNodeReadyFrame.frame C M H env ctx cval root ops presentations cover syntax readings Ready ready_frame root_depth
      prog us ds grp cs ts);[exact H8|econstructor;eassumption|exact IHderiv].
  - intros;constructor.
  - intros ready size bound crests;apply SourceNodeReadyMotive.append.
    + destruct(crests cv nf crest(or_introl eq_refl)H1)as[framed known].
      rewrite Nat.add_0_r in IHderiv1.
      apply(IHderiv1 ready(SourceStackBindings.vars ctx root prog)size bound known framed).
      * rewrite <-size,SourceStackBindings.depth by exact root_depth;lia.
      * rewrite <-(SourceStackBindings.depth ctx root prog root_depth);apply firstn_all.
    + apply(IHderiv2 ready size bound);intros cv' nf' crest' member run;apply(crests cv' nf' crest');[right;exact member|exact run].
  - intros;constructor.
  - replace(base+S j)with(S(base+j))in IHderiv2 by lia.
    apply(SourceNodeReadyFields.telescope ctx root Ready root_depth prog(base+j)a b ts rest IHderiv1 IHderiv2).
  - intros ready bound known;apply SourceNodeReadyMotive.node.
    + unfold SourceNodeReadyMotive.Node;cbn[SourcePosTree.ancestor SourcePosTree.key keyArgs].
      rewrite SourceStackBindings.empty;exact(conj ready(conj bound known)).
    + apply IHderiv;try exact ready;rewrite SourceStackBindings.empty;try assumption.
      apply Forall_forall;intros e member;apply(SourceVariableBindings.known_frame root e).
      * intros i ty found;destruct(bound i(EFVar i ty)found)as[actual[equal[frame _]]];inversion equal;subst;exact frame.
      * exact(proj1(Forall_forall _ _)known e member).
      * exact(proj1(H3 e member)).
Qed.
End Bindings.
End SourceNodeReadiness.
Print Assumptions SourceNodeReadiness.derived.
