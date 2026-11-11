(** The surrounding persistent foundation after an actual general block:
    basis packages, syntax scopes, native equations, raw resolution and
    opaque identities. New data and recursor laws are proved separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail NestedConstructorConstruction NestedConstructedFields
  SourceModelExtension SourceBlockConservative SourceBasisFacts SourceBasisEnvironment SourcePartialInvariant
  SourceInstalledInvariant SourceDataInvariant CachedBlockStatic BlockStaticClosure CoreNative
  NatEquationInvariant NatWfInvariant SourceNativeExtension SourceBlockResolution SourceInstalledResolution
  SourceInstalledReduce SourceReduceInvariant CoreKnot.
Unset Implicit Arguments.
Module NestedBlockPreservation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Preservation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors
    (ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result))(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result))out(em_cval final).
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Local Definition accepted:=NestedConstructorConstruction.accepted_run C M H env old mode fuel decl raw q out result.
Local Definition extension:=NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result final final_growth.
Local Definition reserved:=proj1(SourceBlockConservative.block _ _ _ _ _ accepted).
Local Definition ordinary:=proj2(SourceBlockConservative.block _ _ _ _ _ accepted).
Theorem whole:SourceBasisFacts.Whole out.
Proof.
  intros kind;destruct(SourceInstalledInvariant.whole C M H env old installed kind)as[hl|ha];[left|right];intros ci hi;
    rewrite(reserved _ (SourceBasisFacts.declarations_reserved kind ci hi));[exact(hl ci hi)|exact(ha ci hi)].
Qed.
Theorem dependency:SourceBasisFacts.Loaded out BasisQuot->SourceBasisFacts.Loaded out BasisEq.
Proof.
  intros hq ci hi;rewrite(reserved _ (SourceBasisFacts.declarations_reserved BasisEq ci hi)).
  apply(SourceInstalledInvariant.dependency C M H env old installed);[|exact hi].
  intros x hx;rewrite <-(reserved _ (SourceBasisFacts.declarations_reserved BasisQuot x hx));exact(hq x hx).
Qed.
Theorem agreement:SourcePartialInvariant.Agreement C M H out(em_cval final).
Proof.
  intros n ci hf hb phi;rewrite(reserved n(SourceBasisEnvironment.all_reserved n ci hb))in hf.
  exact(eq_trans(SourceModelExtension.leaf _ _ _ _ extension n ci hf phi)
    (SourceInstalledInvariant.agreement C M H env old installed n ci hf hb phi)).
Qed.
Theorem static:CachedBlockStatic.Holds out.
Proof.
  eapply BlockStaticClosure.block;[|exact accepted];constructor.
  - exact(SourceInstalledInvariant.scoped C M H env old installed).
  - exact(SourceInstalledInvariant.rules C M H env old installed).
  - exact(SourceInstalledInvariant.rhs C M H env old installed).
  - exact(SourceInstalledInvariant.table_scope C M H env old installed).
Qed.
Theorem native_back:forall c,CoreNative.natOpStored out c=true->CoreNative.natOpStored env c=true.
Proof.
  intros c hs;unfold CoreNative.natOpStored in *;destruct(Env_find out c)as[ci|]eqn:hf;[destruct ci|];try discriminate.
  rewrite(ordinary c(CIDefn val value hint)eq_refl hf);reflexivity.
Qed.
Theorem structural:NatEquationInvariant.Certified out(em_cval final).
Proof.
  eapply SourceNativeExtension.Structural.conservative;[exact extension| |exact(SourceInstalledInvariant.structural C M H env old installed)].
  intros c hn hs;exact(native_back c hs).
Qed.
Theorem wf:NatWfInvariant.Certified out(em_cval final).
Proof.
  eapply SourceNativeExtension.WellFounded.conservative;[exact extension| |exact(SourceInstalledInvariant.wf C M H env old installed)].
  intros c hn hs;exact(native_back c hs).
Qed.
Theorem resolution:SourceInstalledResolution.Holds env->SourceInstalledResolution.Holds out.
Proof.
  intro raw_support;eapply SourceBlockResolution.block;[exact accepted| |exact raw_support].
  exact(SourceDataInvariant.table_presence _ _ (SourceInstalledInvariant.data C M H env old installed)).
Qed.
Theorem reduce:SourceReduceInvariant.Certified env old->SourceReduceInvariant.Certified out final.
Proof.
  intro identities;eapply SourceInstalledReduce.data;[exact extension| |exact identities].
  intros c cv hf;exact(ordinary c(CIAxiom cv)eq_refl hf).
Qed.
End Preservation.
End NestedBlockPreservation.
Print Assumptions NestedBlockPreservation.structural.
Print Assumptions NestedBlockPreservation.wf.
Print Assumptions NestedBlockPreservation.reduce.
