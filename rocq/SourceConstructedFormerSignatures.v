(** The actual installed former declarations provide the complete typed
    signature list used by class parameter comparison. Ordered names,
    universe parameters and closed types all come from accepted checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot BlockHoleFacts FormerCheckFacts
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredMetadata
  ClassFormerContext SourceDeclaration.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedFormerSignatures.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Theorem checked:ClassFormerContext.Signatures envC(InductiveBlocks.blockLps(passShape q))
  (InductiveBlocks.memberNames(passShape q))(map cv_type(passFormers q)).
Proof.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))
    as[names[lps rest]].
  rewrite <-names,<-lps,<-(NestedStoredMetadata.names C M H env old mode fuel decl raw q out result).
  assert(all:Forall(fun cv=>ClassFormerContext.Entry envC(ctxLps ctx)(cv_name cv)(cv_type cv))(passFormers q)).
  { apply Forall_forall;intros cv inside;apply In_nth_error in inside as[m selected].
    assert(bound:m<StoredLfpDatum.StoredLfpDatum.members own).
    { change(m<length(ctxNames ctx));rewrite <-(NestedStoredMetadata.names C M H env old mode fuel decl raw q out result),length_map.
      apply nth_error_Some;rewrite selected;discriminate. }
    pose proof(NestedStoredMetadata.member_lookup C M H env old mode fuel decl raw q out result m bound)as found.
    rewrite(NestedStoredMetadata.member_name C M H env old mode fuel decl raw q out result m bound),
      (nth_error_nth _ _ InductiveBlocks.defaultCV selected)in found.
    pose proof(NestedStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q out result shape m bound)as levels.
    rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV selected)in levels.
    destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _
      (NestedPassFacts.formers _ _ _ _ _ _ _ source))))m cv selected)as[ms[msFound[teleRun rest']]].
    pose proof(SourceDeclaration.checked_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ teleRun)))))as scoped.
    exists(CIInd cv(InductiveBlocks.blockCapsAt(passShape q)m(InductiveBlocks.blockRawRec raw)));
      split;[exact found|split;[exact levels|split;[reflexivity|]]].
    rewrite <-levels;exact scoped. }
  unfold ClassFormerContext.Signatures;induction all;cbn[map];constructor;assumption.
Qed.
End Constructed.
End SourceConstructedFormerSignatures.
Print Assumptions SourceConstructedFormerSignatures.checked.
