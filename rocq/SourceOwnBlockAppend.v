(** Appending the current family's presentation preserves every node
    projection: a failed external lookup already falls back to that same
    own family. Consequently full admission and call hypotheses retain
    their meaning when the complete signed context records the own block. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity StoredLfpDatum StoredFamilySelection SourceNodeList SourceNodeAdmissible.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOwnBlockAppend.
Lemma find_default:forall A(p:A->bool)(own:A)xs,
  (match find p(xs++[own])with Some x=>x|None=>own end)=
  (match find p xs with Some x=>x|None=>own end).
Proof. intros A p own xs;induction xs;cbn[find List.app];[destruct(p own);reflexivity|destruct(p a);[reflexivity|exact IHxs]]. Qed.
Lemma selected:forall V(own:StoredLfpDatum.Data V)blocks env n,
  SourceNodeList.selected own(blocks++[own])env n=SourceNodeList.selected own blocks env n.
Proof.
  intros;unfold SourceNodeList.selected,StoredFamilySelection.select.
  destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity;apply find_default.
Qed.
Lemma datum:forall V(own:StoredLfpDatum.Data V)blocks env ns b,
  SourceNodeAdmissible.datum env own(blocks++[own])ns b=SourceNodeAdmissible.datum env own blocks ns b.
Proof. intros V own blocks env ns[|i];[reflexivity|apply selected]. Qed.
Lemma component:forall V(own:StoredLfpDatum.Data V)blocks env ns b n,
  SourceNodeAdmissible.component env own(blocks++[own])ns b n=SourceNodeAdmissible.component env own blocks ns b n.
Proof. intros;unfold SourceNodeAdmissible.component;rewrite datum;reflexivity. Qed.
Section Valuation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:BlockPositivity.NestCtx)(own:StoredLfpDatum.Data V)
  (blocks:list(StoredLfpDatum.Data V))(ns:list NestedPosDeriv.NestedPositivity.PosTree)
  (phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Lemma fitted:forall G prog sigma coordinate b m is,
  SourceNodeAdmissible.FittedOrBelow C M H cval env ctx own(blocks++[own])ns phi base xs G prog sigma coordinate b m is<->
  SourceNodeAdmissible.FittedOrBelow C M H cval env ctx own blocks ns phi base xs G prog sigma coordinate b m is.
Proof.
  intros;unfold SourceNodeAdmissible.FittedOrBelow,SourceNodeAdmissible.indexFit,SourceNodeAdmissible.point.
  rewrite datum;reflexivity.
Qed.
Theorem valuation:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cval env ctx own(blocks++[own])ns phi base xs root owner G prog sigma<->
  SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner G prog sigma.
Proof.
  intros owner G prog sigma;split;intros[sat agree members nested];constructor;[exact sat|exact agree| | |exact sat|exact agree| |].
  - intros m limit is count;apply(proj1(fitted G prog sigma _ _ _ _));apply members;assumption.
  - intros i h found;destruct(nested i h found)as[positive[bound[inside[suffix[equal values]]]]].
    split;[exact positive|split;[exact bound|split;[exact inside|split;[exact suffix|split;[exact equal|]]]]].
    intros is count;pose proof(values is count)as fitted_values;rewrite component in fitted_values;apply(proj1(fitted G prog sigma _ _ _ _));exact fitted_values.
  - intros m limit is count;apply(proj2(fitted G prog sigma _ _ _ _));apply members;assumption.
  - intros i h found;destruct(nested i h found)as[positive[bound[inside[suffix[equal values]]]]].
    split;[exact positive|split;[exact bound|split;[exact inside|split;[exact suffix|split;[exact equal|]]]]].
    intros is count;rewrite component;apply(proj2(fitted G prog sigma _ _ _ _));exact(values is count).
Qed.
Theorem admission:forall par b G rho,
  SourceNodeAdmissible.Adm C M H cval env ctx own(blocks++[own])ns phi base xs root par b G rho<->
  SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root par b G rho.
Proof. intros par[|i]G rho;[reflexivity|unfold SourceNodeAdmissible.Adm;setoid_rewrite valuation;reflexivity]. Qed.
Theorem true_element:forall b m t y,
  SourceNodeAdmissible.trueElement C M H cval env ctx own(blocks++[own])ns phi base xs b m t y<->
  SourceNodeAdmissible.trueElement C M H cval env ctx own blocks ns phi base xs b m t y.
Proof. intros;unfold SourceNodeAdmissible.trueElement;rewrite datum;reflexivity. Qed.
End Valuation.
End SourceOwnBlockAppend.
Print Assumptions SourceOwnBlockAppend.valuation.
