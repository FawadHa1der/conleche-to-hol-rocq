(** Actual accepted nested block capabilities retain their representative
    universe sort and their exact K singleton nullary constructor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredMetadata AcceptedDeclaredSupport
  StoredLfpDatum StoredCapabilitySyntax StoredBlockCapabilities.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredCapabilities.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Capabilities.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation facts:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation p:=(passShape q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec raw).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Proof.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as run.
  unfold blockNestCtx in run;apply bind_ok in run as[cv[firstRun run]];
    apply bind_ok in run as[[ps tail][openRun run]];apply bind_ok in run as[hs[holesRun run]];inversion run;reflexivity.
Qed.
Theorem constructed:StoredCapabilitySyntax.Holds envC datum.
Proof.
  apply(StoredBlockCapabilities.constructed envC datum p ctx isRec(passFormers q)(passCtors q)).
  - exact context_sort.
  - exact(AcceptedDeclaredSupport.sort_defined _ _ _ _ _ _ _ _ _ _ _ shape
      (NestedPassFacts.formers _ _ _ _ _ _ _ facts)(NestedPassFacts.context _ _ _ _ _ _ _ facts)).
  - intros;reflexivity.
  - exact(NestedStoredMetadata.member_lookup C M H env old mode fuel decl raw q out result).
  - exact(NestedStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q out result shape).
  - exact(NestedStoredMetadata.row C M H env old mode fuel decl raw q out result).
  - exact(NestedStoredMetadata.row_count C M H env old mode fuel decl raw q out result).
  - exact(NestedStoredMetadata.constructor_name C M H env old mode fuel decl raw q out result).
  - exact(NestedStoredMetadata.constructor_lookup C M H env old mode fuel decl raw q out result).
  - exact(NestedStoredMetadata.caps_params C M H env old mode fuel decl raw q out result).
Qed.
End Capabilities.
End NestedStoredCapabilities.
Print Assumptions NestedStoredCapabilities.constructed.
