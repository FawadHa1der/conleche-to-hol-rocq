(** The recorded constructor's canonical raw fields and retained fields
    have the same fitted payloads at every candidate tuple. The contextual
    reading premise is discharged by StoredCanonicalContext, rather than
    supplied as a semantic constructor kit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockPositivity OpenTyping HoleMono Tuple NormalTeleAcc
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredCanonicalContext.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCanonicalFields.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Local Abbreviation values:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation frozen:=(StoredLfpDatum.frozenEnv datum).
Theorem entry:forall c j cv np nf,
  StoredConstructorReading.Entry C M H datum env c j cv np nf->forall psi,
  exists crest fields,
    BlockPositivity.nestCanonCrest(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np(cv_type cv)=Some crest /\
    BlockPositivity.nestOcc(StoredLfpDatum.names datum)0 0 crest=false /\
    OpenTyping.readAt(np+StoredLfpDatum.members datum)crest=
      InductiveBlocks.mkPis fields(mkAppN(EBVar(nf+(StoredLfpDatum.members datum-1-c)))
        (StoredLfpDatum.resultIndices datum psi c j)) /\
    length fields=nf /\length(StoredLfpDatum.fields datum psi c j)=nf /\
    forall base ps X,length ps=np->
      StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
      Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
        (StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base))X->forall xs,
      HoleMonotonicity.SpineFit values frozen psi
        (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)X)fields xs<->
      HoleMonotonicity.SpineFit values frozen psi
        (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)X)(StoredLfpDatum.fields datum psi c j)xs.
Proof.
  intros c j cv np nf stored psi.
  destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf stored)
    as[crest[run[free reading]]].
  destruct(reading psi)as[count[field_count[fields[types[type[fields_count[holes domains]]]]]]].
  exists crest,fields;split;[exact run|split;[exact free|split;[exact type|split;[exact fields_count|split;[exact field_count|]]]]].
  intros base ps X size sat candidate xs.
  pose proof(StoredCanonicalContext.satisfied C M H env cval datum clause signature syntax np types holes psi base ps X
    count size sat candidate)as context.
  exact(NormalTelescopeAccessibility.fieldsEq_fits C M H values frozen psi fields(StoredLfpDatum.fields datum psi c j)
    _ domains _ (conj context context)xs).
Qed.
Theorem constructor:forall c,c<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum c->
  StoredConstructorReading.Holds C M H datum env->forall psi,
  exists cv np nf crest fields,
    Env_find env(StoredLfpDatum.constructorName datum c j)=Some(CICtor cv np nf) /\
    BlockPositivity.nestCanonCrest(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np(cv_type cv)=Some crest /\
    OpenTyping.readAt(np+StoredLfpDatum.members datum)crest=
      InductiveBlocks.mkPis fields(mkAppN(EBVar(nf+(StoredLfpDatum.members datum-1-c)))
        (StoredLfpDatum.resultIndices datum psi c j)) /\
    length fields=nf /\
    forall base ps X,length ps=np->
      StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
      Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
        (StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base))X->forall xs,
      HoleMonotonicity.SpineFit values frozen psi
        (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)X)fields xs<->
      HoleMonotonicity.SpineFit values frozen psi
        (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)X)(StoredLfpDatum.fields datum psi c j)xs.
Proof.
  intros c bound j selected readings psi.
  destruct(StoredConstructorReading.constructors C M H datum env readings c bound j selected)as[cv[np[nf stored]]].
  destruct(entry c j cv np nf stored psi)as[crest[fields[run[free[type[count[retained fit]]]]]]].
  exists cv,np,nf,crest,fields;split;[exact(StoredConstructorReading.lookup C M H datum env c j cv np nf stored)|].
  exact(conj run(conj type(conj count fit))).
Qed.
End Fields.
End StoredCanonicalFields.
Print Assumptions StoredCanonicalFields.constructor.
