(** Foundation assembly for the same unrestricted nested constructor
    construction and its final recursor model. All static data, native,
    scope, resolution and reduction fields are derived here. The remaining
    recursor evidence is an explicit input from the recursor construction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc
  NestedConstructorConstruction SourceModelExtension SourceSignedFoundation
  SourceStoredFoundation SourceFoundation SourceInstalledInvariant SourceRecursorEvidence
  NestedBlockPreservation NestedBlockData CachedBlockStatic.
Unset Implicit Arguments.
Module NestedBlockFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors
    (ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result))
    (passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result))out(em_cval final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition old_foundation:=SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior).
Local Definition installed:=SourceFoundation.semantic C M H env old old_foundation.
Local Definition static:=NestedBlockPreservation.static C M H env old mode fuel decl raw q out result installed.
Theorem assemble:SourceRecursorEvidence.Holds out(em_cval final)->SourceFoundation.Holds C M H out final.
Proof.
  intro recursors;constructor.
  - constructor.
    + exact(NestedBlockPreservation.whole C M H env old mode fuel decl raw q out result installed).
    + exact(NestedBlockPreservation.dependency C M H env old mode fuel decl raw q out result installed).
    + exact(NestedBlockPreservation.agreement C M H env old mode fuel decl raw q out result final final_growth installed).
    + exact(CachedBlockStatic.scopes out static).
    + exact(CachedBlockStatic.tables out static).
    + exact(CachedBlockStatic.rules out static).
    + exact(CachedBlockStatic.rhs out static).
    + exact(NestedBlockPreservation.structural C M H env old mode fuel decl raw q out result final final_growth installed).
    + exact(NestedBlockPreservation.wf C M H env old mode fuel decl raw q out result final final_growth installed).
    + exact(NestedBlockData.installed C M H env old mode fuel sourceNp decl raw q out result final final_growth
        shape prior verified OccChoice TupleExt TreeMeta).
    + exact recursors.
  - exact(NestedBlockPreservation.resolution C M H env old mode fuel decl raw q out result installed
      (SourceFoundation.resolution C M H env old old_foundation)).
  - exact(NestedBlockPreservation.reduce C M H env old mode fuel decl raw q out result final final_growth
      (SourceFoundation.reduce C M H env old old_foundation)).
Qed.
End Foundation.
End NestedBlockFoundation.
Print Assumptions NestedBlockFoundation.assemble.
