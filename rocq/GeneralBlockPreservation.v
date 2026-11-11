(** The surrounding persistent foundation after an actual general block:
    basis packages, syntax scopes, native equations, raw resolution and
    opaque identities. New data and recursor laws are proved separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail GeneralBlockConstruction GeneralConstructedFields
  SourceModelExtension SourceBlockConservative SourceBasisFacts SourceBasisEnvironment SourcePartialInvariant
  SourceInstalledInvariant SourceDataInvariant CachedBlockStatic BlockStaticClosure CoreNative
  NatEquationInvariant NatWfInvariant SourceNativeExtension SourceBlockResolution SourceInstalledResolution
  SourceInstalledReduce SourceReduceInvariant.
Unset Implicit Arguments.
Module GeneralBlockPreservation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module I:=SourceInstalledInvariant.
Module BF:=SourceBasisFacts.
Section Preservation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:GeneralBlockConstruction.Result C M H env old ops raw q out).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops raw q out result).
Hypothesis installed:I.Holds C M H env old.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Local Definition extension:=GeneralConstructedFields.old_extension C M H env old ops raw q out result.
Local Definition reserved:=proj1(SourceBlockConservative.block _ _ _ _ _ accepted).
Local Definition ordinary:=proj2(SourceBlockConservative.block _ _ _ _ _ accepted).
Theorem whole:BF.Whole out.
Proof.
  intros kind;destruct(I.whole C M H env old installed kind)as[hl|ha];[left|right];intros ci hi;
    rewrite(reserved _ (BF.declarations_reserved kind ci hi));[exact(hl ci hi)|exact(ha ci hi)].
Qed.
Theorem dependency:BF.Loaded out BasisQuot->BF.Loaded out BasisEq.
Proof.
  intros hq ci hi;rewrite(reserved _ (BF.declarations_reserved BasisEq ci hi)).
  apply(I.dependency C M H env old installed);[|exact hi].
  intros x hx;rewrite <-(reserved _ (BF.declarations_reserved BasisQuot x hx));exact(hq x hx).
Qed.
Theorem agreement:SourcePartialInvariant.Agreement C M H out(em_cval final).
Proof.
  intros n ci hf hb phi;rewrite(reserved n(SourceBasisEnvironment.all_reserved n ci hb))in hf.
  rewrite(SourceModelExtension.leaf _ _ _ _ extension n ci hf phi).
  exact(I.agreement C M H env old installed n ci hf hb phi).
Qed.
Theorem static:CachedBlockStatic.Holds out.
Proof.
  eapply BlockStaticClosure.block;[|exact accepted];constructor.
  - exact(I.scoped C M H env old installed).
  - exact(I.rules C M H env old installed).
  - exact(I.rhs C M H env old installed).
  - exact(I.table_scope C M H env old installed).
Qed.
Theorem native_back:forall c,CoreNative.natOpStored out c=true->CoreNative.natOpStored env c=true.
Proof.
  intros c hs;unfold CoreNative.natOpStored in *;destruct(Env_find out c)as[ci|]eqn:hf;[destruct ci|];try discriminate.
  rewrite(ordinary c(CIDefn val value hint)eq_refl hf);reflexivity.
Qed.
Theorem structural:NatEquationInvariant.Certified out(em_cval final).
Proof.
  eapply SourceNativeExtension.Structural.conservative;[exact extension| |exact(I.structural C M H env old installed)].
  intros c hn hs;exact(native_back c hs).
Qed.
Theorem wf:NatWfInvariant.Certified out(em_cval final).
Proof.
  eapply SourceNativeExtension.WellFounded.conservative;[exact extension| |exact(I.wf C M H env old installed)].
  intros c hn hs;exact(native_back c hs).
Qed.
Theorem resolution:SourceInstalledResolution.Holds env->SourceInstalledResolution.Holds out.
Proof.
  intro raw_support;eapply SourceBlockResolution.block;[exact accepted| |exact raw_support].
  exact(SourceDataInvariant.table_presence _ _ (I.data C M H env old installed)).
Qed.
Theorem reduce:SourceReduceInvariant.Certified env old->SourceReduceInvariant.Certified out final.
Proof.
  intro identities;eapply SourceInstalledReduce.data;[exact extension| |exact identities].
  intros c cv hf;exact(ordinary c(CIAxiom cv)eq_refl hf).
Qed.
End Preservation.
End GeneralBlockPreservation.
Print Assumptions GeneralBlockPreservation.structural.
Print Assumptions GeneralBlockPreservation.wf.
Print Assumptions GeneralBlockPreservation.reduce.
