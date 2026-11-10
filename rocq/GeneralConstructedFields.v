(** Exact field equations of every constructed constructor, transported
    to the final model. Arity and payload length come from executed
    constructor checks and the retained normalized field derivation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics BlockParts BlockInstall BlockPositivity BlockTail
  FlatBlockAccess FieldWalkFacts FieldInvariants CtorDataExtraction ConstructorBatchFacts FormerCheckFacts
  SourceFlatPassWitness GeneralBlockConstruction SourceConstructorArity ConstructorFieldValue
  SourceConstructorFields SourceModelExtension EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralConstructedFields.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module B:=InductiveBlocks.
Module R:=GeneralBlockConstruction.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(raw:B.BlockShape)(q:BlockPass)(out:Env)
  (result:R.Result C M H env old ops raw q out).
Local Abbreviation ctx:=(R.context C M H env old ops raw q out result).
Local Abbreviation ds:=(R.data C M H env old ops raw q out result).
Local Abbreviation data:=(fun m=>nth m ds []).
Local Abbreviation holes:=(R.holes C M H env old ops raw q out result).
Local Abbreviation outs:=(R.outputs C M H env old ops raw q out result).
Local Abbreviation first:=(R.first C M H env old ops raw q out result).
Local Abbreviation middle:=(R.middle C M H env old ops raw q out result).
Local Abbreviation final:=(R.final C M H env old ops raw q out result).
Local Abbreviation env2:=(B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Definition facts:=R.source C M H env old ops raw q out result.
Theorem old_extension:SourceModelExtension.Holds env(em_cval old)out(em_cval final).
Proof.
  eapply SourceModelExtension.trans.
  - exact(SourceModelExtension.grows _ _ _ _(R.first_growth C M H env old ops raw q out result)).
  - eapply SourceModelExtension.trans.
    + exact(SourceModelExtension.grows _ _ _ _(R.middle_growth C M H env old ops raw q out result)).
    + exact(R.final_growth C M H env old ops raw q out result).
Qed.
Theorem arities:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  length(FormerCheckFacts.parameters(ctxNumParams ctx)cv)=ctxNumParams ctx /\
  length(nth j(FlatBlockAccessibility.fields ctx data m)[])=nf.
Proof.
  intros m cs hc j cv nf hj.
  pose proof(SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts)as aligned.
  pose proof(ConstructorBatchFacts.group_matches ops(passEnv q)ctx holes(passCtors q)outs ds aligned m cs hc)as group.
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ group j(cv,nf)hj)as[recorded[d[ho[hd hmatch]]]].
  split.
  - pose proof(SourceConstructorArity.block _ _ _ _ _ _ _ (SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts))as hparams.
    pose proof(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts)as hnp;rewrite hnp.
    exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)hparams cs(nth_error_In _ _ hc))(cv,nf)(nth_error_In _ _ hj)).
  - unfold ConstructorBatchFacts.data in hd.
    assert(hfield:nth_error(FlatBlockAccessibility.fields ctx data m)j=Some(FlatBlockAccessibility.normalFields ctx d)).
    { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
    rewrite(nth_error_nth _ _ [] hfield).
    unfold FlatBlockAccessibility.normalFields;rewrite ConstructorFieldInvariants.readFields_length.
    destruct hmatch as[[hderiv rest][hn more]].
    rewrite(proj2(proj2(ConstructorFieldWalk.fieldsD_lengths ops(passEnv q)ctx[] _ _ _ _ _ _ _ hderiv))).
    exact hn.
Qed.
Theorem middle_law:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  SourceConstructorFields.Law env2(em_cval middle)(cv_name cv)(ctxNumParams ctx)nf.
Proof.
  intros m cs hc j cv nf hj.
  destruct(arities m cs hc j cv nf hj)as[hp hf].
  destruct(R.constructor_values C M H env old ops raw q out result m cs hc j cv nf hj)as[lookup assigned].
  unfold SourceConstructorFields.Law;eapply(ConstructorFieldValue.named C M H);
    [exact lookup|exact hp|exact hf|exact assigned].
Qed.
Theorem final_law:forall m cs,nth_error(passCtors q)m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  SourceConstructorFields.Law out(em_cval final)(cv_name cv)(B.bs_nP(passShape q))nf.
Proof.
  intros m cs hc j cv nf hj;rewrite <-(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts).
  exact(SourceConstructorFields.extension env2(em_cval middle)out(em_cval final)(cv_name cv)cv(ctxNumParams ctx)nf
    (R.final_growth C M H env old ops raw q out result)
    (proj1(R.constructor_values C M H env old ops raw q out result m cs hc j cv nf hj))
    (middle_law m cs hc j cv nf hj)).
Qed.
End Fields.
End GeneralConstructedFields.
Print Assumptions GeneralConstructedFields.final_law.
