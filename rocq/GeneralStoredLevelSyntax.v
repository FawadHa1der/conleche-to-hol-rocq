(** Universe congruence for the actual constructed stored datum. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts AcceptedIndexBounds
  AcceptedMotiveRange FlatBlockAccess GeneralBlockConstruction GeneralStoredParameters StoredIndexedDatum StoredLfpDatum StoredLevelSyntax StoredIndexedLevelSyntax GeneralStoredDatum.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredLevelSyntax.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Syntax.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation rows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation data:=(fun m=>nth m(GeneralBlockConstruction.data C M H env old ops rawp q out result)[]).
Theorem holds:StoredLevelSyntax.Holds(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Proof.
  unfold GeneralStoredDatum.datum;apply StoredIndexedLevelSyntax.holds.
  - intros;apply Level_eval_phi_congr;assumption.
  - intros;apply Level_eval_phi_congr;assumption.
  - exact(em_cval_congr first).
Qed.
End Syntax.
End GeneralStoredLevelSyntax.
Print Assumptions GeneralStoredLevelSyntax.holds.
