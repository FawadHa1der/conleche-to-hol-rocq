(** The concrete stored datum of the actually constructed flat block.
    Frozen expressions use its former-stage model; the final named values
    are connected by the separate presentation proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts AcceptedIndexBounds
  AcceptedMotiveRange FlatBlockAccess GeneralBlockConstruction GeneralStoredParameters StoredIndexedDatum StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredDatum.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Datum.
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
Definition datum:StoredLfpDatum.Data V:=StoredIndexedDatum.datum C M H(passEnv q)(em_cval first)(ctxNames ctx)
  (fun psi=>Level_eval psi(ctxSort ctx))(fun m psi=>Level_eval psi(AcceptedIndexBounds.level ctx rows m))
  (GeneralStoredParameters.common C M H env old mode fuel rawp q out result)
  (AcceptedMotiveRange.parameters(passFormers q)ctx)
  (fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m(passFormers q)InductiveBlocks.defaultCV))
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
  (fun m j=>cv_name(fst(nth j(nth m(passCtors q)[])(InductiveBlocks.defaultCV,0)))).
End Datum.
End GeneralStoredDatum.
