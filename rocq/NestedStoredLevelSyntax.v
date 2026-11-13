(** Universe congruence for the actual constructed stored datum. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts AcceptedIndexBounds
  AcceptedMotiveRange NestedConstructorConstruction NestedStoredParameters SourceNestedBlockAccessibility
  StoredIndexedDatum StoredLfpDatum StoredLevelSyntax StoredIndexedLevelSyntax NestedStoredDatum.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredLevelSyntax.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Syntax.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation data:=(fun m=>nth m(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result)[]).
Theorem holds:StoredLevelSyntax.Holds(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Proof.
  unfold NestedStoredDatum.datum;apply StoredIndexedLevelSyntax.holds.
  - intros;apply Level_eval_phi_congr;assumption.
  - intros;apply Level_eval_phi_congr;assumption.
  - exact(em_cval_congr first).
Qed.
End Syntax.
End NestedStoredLevelSyntax.
Print Assumptions NestedStoredLevelSyntax.holds.
