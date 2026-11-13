(** The actual constructor model records both previous external families
    and the new own family. Appending the own presentation and updating
    ctxFind preserve full node admission, so runtime laws can use the
    complete signed context without changing the chosen node semantics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot NestedConstructorConstruction NestedStoredDatum NestedSignedContext
  SourceSignedFoundation SourceStoredFoundation SourceSignedContext StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility
  SourceConstructorContext NestedContextReindex SourceOwnBlockAppend SourceContextValuation SourceNodeList SourceNodeAdmissible.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedFullContext.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation oldBlocks:=(SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Definition signed:SourceSignedContext.Holds C M H envC(em_cval middle)next:=
  NestedSignedContext.context C M H env old mode fuel sourceNp decl raw q out result shape prior verified
    TupleExt OccChoice TreeMeta next(fun _=>eq_refl).
Definition allBlocks:=StoredContainerCoverage.blocks C M H(em_cval middle)
  (StoredPresentationVisibility.presentations C M H envC(em_cval middle)(SourceSignedContext.recorded C M H _ _ _ signed)).
Theorem blocks:allBlocks=oldBlocks++[own].
Proof. reflexivity. Qed.
Theorem own_recorded:In own allBlocks.
Proof. rewrite blocks;apply in_app_iff;right;left;reflexivity. Qed.
Theorem selection:forall n,SourceNodeList.selected own allBlocks envC n=SourceNodeList.selected own oldBlocks envC n.
Proof. intros;rewrite blocks;apply SourceOwnBlockAppend.selected. Qed.
Theorem valuation:forall ns phi base xs root owner G prog sigma,
  SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root owner G prog sigma<->
  SourceNodeAdmissible.Val C M H(em_cval middle)envC ctx own oldBlocks ns phi base xs root owner G prog sigma.
Proof.
  intros;rewrite blocks,SourceOwnBlockAppend.valuation.
  symmetry;exact(SourceContextValuation.valuation C M H(em_cval middle)envC ctx(Env_find envC)phi base xs own oldBlocks ns root
    (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))owner G prog sigma).
Qed.
Theorem admission:forall ns phi base xs root par b G rho,
  SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks ns phi base xs root par b G rho<->
  SourceNodeAdmissible.Adm C M H(em_cval middle)envC ctx own oldBlocks ns phi base xs root par b G rho.
Proof.
  intros;rewrite blocks,SourceOwnBlockAppend.admission.
  symmetry;exact(SourceContextValuation.admission C M H(em_cval middle)envC ctx(Env_find envC)phi base xs own oldBlocks ns root
    (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))par b G rho).
Qed.
Theorem true_element:forall ns phi base xs b m t y,
  SourceNodeAdmissible.trueElement C M H(em_cval middle)envC next own allBlocks ns phi base xs b m t y<->
  SourceNodeAdmissible.trueElement C M H(em_cval middle)envC ctx own oldBlocks ns phi base xs b m t y.
Proof.
  intros;rewrite blocks,SourceOwnBlockAppend.true_element.
  unfold SourceNodeAdmissible.trueElement;rewrite <-(SourceContextValuation.frame C M H(em_cval middle)envC ctx(Env_find envC)phi base xs ns b);reflexivity.
Qed.
End Constructed.
End SourceConstructedFullContext.
Print Assumptions SourceConstructedFullContext.signed.
Print Assumptions SourceConstructedFullContext.valuation.
