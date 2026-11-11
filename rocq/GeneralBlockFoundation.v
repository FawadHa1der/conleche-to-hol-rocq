(** Assembly at the actual block boundary. Every non-recursor field is
    derived from accepted checks and the retained construction. The runtime
    recursor evidence is supplied separately by the constructed recursor
    witness for this exact final model; it is not an acceptance axiom. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail HoleAcc CoreKnot
  SourceInstalledInvariant SourceInstalledResolution SourceRecursorEvidence SourceFoundation
  GeneralBlockConstruction GeneralBlockData GeneralBlockPreservation CachedBlockStatic.
Unset Implicit Arguments.
Module GeneralBlockFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops raw q out.
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops raw q out result).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis foundation:SourceFoundation.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Hypothesis tail:checkBlockTail ops decl q=ret out.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition installed:=SourceFoundation.semantic C M H env old foundation.
Local Definition raw_support:=SourceFoundation.resolution C M H env old foundation.
Local Definition static:=GeneralBlockPreservation.static C M H env old ops decl raw out installed accepted.
Theorem assemble:SourceRecursorEvidence.Holds out(em_cval final)->SourceFoundation.Holds C M H out final.
Proof.
  intro recursors;constructor.
  - constructor.
    + exact(GeneralBlockPreservation.whole C M H env old ops decl raw out installed accepted).
    + exact(GeneralBlockPreservation.dependency C M H env old ops decl raw out installed accepted).
    + exact(GeneralBlockPreservation.agreement C M H env old ops decl raw q out result installed accepted).
    + exact(CachedBlockStatic.scopes out static).
    + exact(CachedBlockStatic.tables out static).
    + exact(CachedBlockStatic.rules out static).
    + exact(CachedBlockStatic.rhs out static).
    + exact(GeneralBlockPreservation.structural C M H env old ops decl raw q out result installed accepted).
    + exact(GeneralBlockPreservation.wf C M H env old ops decl raw q out result installed accepted).
    + eapply GeneralBlockData.installed with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(block:=decl);
        first[eassumption|exact installed|exact raw_support].
    + exact recursors.
  - exact(GeneralBlockPreservation.resolution C M H env old ops decl raw out installed accepted raw_support).
  - exact(GeneralBlockPreservation.reduce C M H env old ops decl raw q out result accepted
      (SourceFoundation.reduce C M H env old foundation)).
Qed.
End Foundation.
End GeneralBlockFoundation.
Print Assumptions GeneralBlockFoundation.assemble.
