(** The unrestricted nested installer retains capability provenance in
    the identical final model and the exact appended presentation list. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation SourceCapableFoundation StoredCapabilitySyntax
  NestedConstructorConstruction NestedStoredDatum NestedSignedFoundation
  SourceConstructedCapabilities SourceRecursorEvidence.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCapableFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Construction.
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
Variable prior:SourceCapableFoundation.State C M H env old.
Local Definition signed:=SourceCapableFoundation.signed C M H env old prior.
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis recursors:SourceRecursorEvidence.Holds out(em_cval final).
Definition installed:SourceCapableFoundation.State C M H out final.
Proof.
  refine({|SourceCapableFoundation.signed:=NestedSignedFoundation.installed C M H env old mode fuel sourceNp decl raw q out result
    final final_growth shape signed verified OccChoice TupleExt TreeMeta recursors|}).
  change(StoredCapabilitySyntax.Coverage out
    (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old signed)++
      [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result])).
  exact(SourceConstructedCapabilities.constructed C M H env old mode fuel sourceNp decl raw q out result
    final final_growth shape signed(SourceCapableFoundation.capabilities C M H env old prior)).
Defined.
Theorem blocks:SourceStoredFoundation.blocks C M H out final
  (SourceSignedFoundation.stored C M H out final(SourceCapableFoundation.signed C M H out final installed))=
  SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old signed)++
    [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result].
Proof. reflexivity. Qed.
End Construction.
End NestedCapableFoundation.
Print Assumptions NestedCapableFoundation.installed.
