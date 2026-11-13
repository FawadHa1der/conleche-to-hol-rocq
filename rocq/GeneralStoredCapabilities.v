(** Actual accepted general block capabilities retain their representative
    universe sort and their exact K singleton nullary constructor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot
  GeneralBlockConstruction SourceFlatPassWitness GeneralStoredDatum GeneralStoredMetadata AcceptedDeclaredSupport
  StoredLfpDatum StoredCapabilitySyntax StoredBlockCapabilities.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredCapabilities.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Capabilities.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops raw q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops raw q out result).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel raw q out result).
Local Abbreviation facts:=(GeneralBlockConstruction.source C M H env old ops raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation p:=(passShape q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec raw).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Proof.
  pose proof(SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts)as run.
  unfold blockNestCtx in run;apply bind_ok in run as[cv[firstRun run]];
    apply bind_ok in run as[[ps tail][openRun run]];apply bind_ok in run as[hs[holesRun run]];inversion run;reflexivity.
Qed.
Theorem constructed:StoredCapabilitySyntax.Holds out datum.
Proof.
  apply(StoredBlockCapabilities.constructed out datum p ctx isRec(passFormers q)(passCtors q)).
  - exact context_sort.
  - exact(AcceptedDeclaredSupport.sort_defined _ _ _ _ _ _ _ _ _ _ _ shape
      (SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts)(SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts)).
  - intros;reflexivity.
  - exact(GeneralStoredMetadata.member_lookup C M H env old mode fuel decl raw q out result accepted).
  - exact(GeneralStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q out result shape).
  - exact(GeneralStoredMetadata.row C M H env old mode fuel raw q out result).
  - exact(GeneralStoredMetadata.row_count C M H env old mode fuel raw q out result).
  - exact(GeneralStoredMetadata.constructor_name C M H env old mode fuel raw q out result).
  - exact(GeneralStoredMetadata.constructor_lookup C M H env old mode fuel raw q out result).
  - exact(GeneralStoredMetadata.caps_params C M H env old mode fuel raw q out result).
Qed.
End Capabilities.
End GeneralStoredCapabilities.
Print Assumptions GeneralStoredCapabilities.constructed.
