(** Node valuation/admission is unchanged by the constructed context
    lookup update. The environment and semantic model are fixed here;
    only ctxFind changes, and its inductive declarations are preserved. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity NestedPosDeriv NestedContextReindex NestedContextSyntax HoleMono
  StoredLfpDatum SourcePosTree SourceStackBindings SourceNodeReadback SourceNodeValuation
  SourceRootValuation SourceNodeList SourceNodeOwners SourceNodeAdmissible.
Import ListNotations.
Unset Implicit Arguments.
Module SourceContextValuation.
Import BlockPositivity NestedPositivity.
Section Valuation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(find:Name->option ConstantInfo)
  (phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Theorem true_value:forall prog,SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog=
  SourceNodeValuation.trueVal C M H cval env phi next base xs prog.
Proof.
  intro prog;unfold SourceNodeValuation.trueVal,SourceNodeValuation.values,SourceNodeValuation.holeValues,SourceNodeValuation.imageValue.
  rewrite(NestedContextSyntax.image ctx find prog);reflexivity.
Qed.
Theorem node_frame:forall t,SourceNodeList.nodeFrame C M H cval env ctx phi base xs t=
  SourceNodeList.nodeFrame C M H cval env next phi base xs t.
Proof. intro t;unfold SourceNodeList.nodeFrame;rewrite true_value;reflexivity. Qed.
Theorem frame:forall ns b,SourceNodeAdmissible.frame C M H cval env ctx ns phi base xs b=
  SourceNodeAdmissible.frame C M H cval env next ns phi base xs b.
Proof. intros ns[|i];[reflexivity|apply node_frame]. Qed.
Theorem key_frame:forall prog sigma args,
  SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma args=
  SourceNodeAdmissible.keyFrame C M H cval env next phi base prog sigma args.
Proof. reflexivity. Qed.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(ns:list PosTree)(root:list Expr).
Theorem fitted:forall G prog sigma coordinate b m is,
  SourceNodeAdmissible.FittedOrBelow C M H cval env ctx own blocks ns phi base xs G prog sigma coordinate b m is<->
  SourceNodeAdmissible.FittedOrBelow C M H cval env next own blocks ns phi base xs G prog sigma coordinate b m is.
Proof.
  intros;unfold SourceNodeAdmissible.FittedOrBelow,SourceNodeAdmissible.indexFit.
  rewrite frame,true_value;reflexivity.
Qed.
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(find n).
Theorem valuation:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner G prog sigma<->
  SourceNodeAdmissible.Val C M H cval env next own blocks ns phi base xs root owner G prog sigma.
Proof.
  intros owner G prog sigma;split;intros[satisfied agree members nested];constructor.
  - rewrite <-(NestedContextSyntax.variables ctx find inds root prog);exact satisfied.
  - rewrite <-true_value;exact agree.
  - intros m bound is count;apply(proj1(fitted G prog sigma _ _ _ _));apply members;assumption.
  - intros i h found;destruct(nested i h found)as[positive[bounded[inside[suffix[equal values]]]]].
    split;[exact positive|split;[exact bounded|split;[exact inside|split;[exact suffix|split]]]].
    + rewrite <-true_value,<-frame;exact equal.
    + intros is count;apply(proj1(fitted G prog sigma _ _ _ _));apply values.
      rewrite(NestedContextReindex.arity ctx find inds);exact count.
  - rewrite(NestedContextSyntax.variables ctx find inds root prog);exact satisfied.
  - rewrite true_value;exact agree.
  - intros m bound is count;apply(proj2(fitted G prog sigma _ _ _ _));apply members;assumption.
  - intros i h found;destruct(nested i h found)as[positive[bounded[inside[suffix[equal values]]]]].
    split;[exact positive|split;[exact bounded|split;[exact inside|split;[exact suffix|split]]]].
    + rewrite true_value,frame;exact equal.
    + intros is count;apply(proj2(fitted G prog sigma _ _ _ _));apply values.
      rewrite <-(NestedContextReindex.arity ctx find inds);exact count.
Qed.
Theorem admission:forall par b G rho,
  SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root par b G rho<->
  SourceNodeAdmissible.Adm C M H cval env next own blocks ns phi base xs root par b G rho.
Proof.
  intros par[|i]G rho;[reflexivity|].
  unfold SourceNodeAdmissible.Adm;setoid_rewrite valuation;reflexivity.
Qed.
End Valuation.
End SourceContextValuation.
Print Assumptions SourceContextValuation.valuation.
Print Assumptions SourceContextValuation.admission.
