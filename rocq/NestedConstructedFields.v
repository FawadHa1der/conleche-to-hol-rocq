(** Exact field equations of every constructed constructor, transported
    to the final model. Arity and payload length come from executed
    constructor checks and the retained normalized field derivation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics BlockParts BlockInstall BlockPositivity BlockTail
  FlatBlockAccess FlatTeleAcc FieldWalkFacts FieldInvariants CtorDataExtraction ConstructorBatchFacts FormerCheckFacts
  NestedPassFacts NestedConstructorConstruction SourceConstructorArity ConstructorFieldValue
  SourceConstructorFields SourceModelExtension EnvironmentGrowth CoreKnot NestedRootData NestedSemanticData
  NestedDataRows NestedTelescopeLengths SourceNestedBlockAccessibility BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructedFields.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation ds:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result).
Local Abbreviation data:=(NestedSemanticData.table ds).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds env2(em_cval middle)out(em_cval final).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result.
Theorem old_extension:SourceModelExtension.Holds env(em_cval old)out(em_cval final).
Proof.
  eapply SourceModelExtension.trans.
  - exact(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result)).
  - eapply SourceModelExtension.trans.
    + exact(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result)).
    + exact final_growth.
Qed.
Lemma parameters_count:ctxNumParams ctx=InductiveBlocks.bs_nP(passShape q).
Proof. exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ facts))))). Qed.
Theorem arities:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  length(FormerCheckFacts.parameters(ctxNumParams ctx)cv)=ctxNumParams ctx /\
  length(nth j(FlatBlockAccessibility.fields ctx data m)[])=nf.
Proof.
  intros m cs row j cv nf item.
  pose proof(NestedPassFacts.alignment _ _ _ _ _ _ _ facts)as matching.
  destruct(NestedDataRows.forward _ _ _ _ _ matching m cs row)as[entries[selectedRow group]].
  destruct(NestedDataRows.forward _ _ _ _ _ group j(cv,nf)item)as[d[selected datum]].
  split.
  - pose proof(SourceConstructorArity.block _ _ _ _ _ _ _(NestedPassFacts.groups _ _ _ _ _ _ _ facts))as params.
    rewrite parameters_count.
    exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)params cs(nth_error_In _ _ row))(cv,nf)(nth_error_In _ _ item)).
  - rewrite NestedSemanticData.fields;unfold SourceNestedBlockAccessibility.fields.
    rewrite(nth_error_nth _ _ [] selectedRow).
    assert(field:nth_error(map(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))entries)j=
      Some(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))).
    { rewrite nth_error_map,selected;reflexivity. }
    rewrite(nth_error_nth _ _ []field),ConstructorFieldInvariants.readFields_length.
    destruct datum as[source[count[unique[crest[ty[sv[trees[infer[sort[walk rest]]]]]]]]]].
    pose proof(NestedTelescopeLengths.lengths _ _ _ _ _ walk)as lengths;cbn[NestedTelescopeLengths.Lengths]in lengths.
    cbn[fst snd]in count;exact(eq_trans(proj2 lengths)count).
Qed.
Theorem middle_law:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  SourceConstructorFields.Law env2(em_cval middle)(cv_name cv)(ctxNumParams ctx)nf.
Proof.
  intros m cs hc j cv nf hj.
  destruct(arities m cs hc j cv nf hj)as[hp hf].
  destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl raw q out result m cs hc j cv nf hj)as[lookup assigned].
  unfold SourceConstructorFields.Law;eapply(ConstructorFieldValue.named C M H);
    [exact lookup|exact hp|exact hf|exact assigned].
Qed.
Theorem final_law:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  SourceConstructorFields.Law out(em_cval final)(cv_name cv)(InductiveBlocks.bs_nP(passShape q))nf.
Proof.
  intros m cs hc j cv nf hj;rewrite <-parameters_count.
  exact(SourceConstructorFields.extension env2(em_cval middle)out(em_cval final)(cv_name cv)cv(ctxNumParams ctx)nf
    final_growth
    (proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl raw q out result m cs hc j cv nf hj))
    (middle_law m cs hc j cv nf hj)).
Qed.
End Fields.
End NestedConstructedFields.
Print Assumptions NestedConstructedFields.final_law.
