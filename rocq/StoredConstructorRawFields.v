(** A retained stored constructor payload fits its original raw fields
    at the same actual parameters. The canonical image law and every
    frozen/current reading are derived from installed companions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono Tuple FlatConstructorInstall SourceFrame StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredCanonicalFields StoredConstructorImage CanonicalConstructorDomains NestedFrozenFields.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorRawFields.
Import BlockInstallation BlockPositivity OpenTyping.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall psi base ps,length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  exists params body raw leaf,
    InductiveBlocks.stripPis np(cv_type cv)=Some(params,body) /\
    InductiveBlocks.stripPis nf body=Some(raw,leaf) /\
    forall xs,
      HoleMonotonicity.SpineFit cval env psi(HoleMonotonicity.consList ps base)raw xs <->
      HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
        (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
          (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
        (StoredLfpDatum.fields datum psi c j)xs.
Proof.
  intros c j cv np nf entry psi base ps count sat.
  destruct(StoredCanonicalFields.entry C M H env cval datum clause signature syntax c j cv np nf entry psi)
    as[crest[fields[canon[free[reading[fieldCount[retainedCount fitting]]]]]]].
  pose proof(StoredConstructorImage.checked C M H env cval datum clause signature levels names c j cv np nf entry
    psi base ps count sat)as images.
  assert(noFree:fvarRange(cv_type cv)=0).
  { exact(FlatConstructorInstallation.hasFvar_range _(StoredConstructorReading.closed C M H datum env c j cv np nf entry)). }
  assert(noBound:bvarBound(cv_type cv)=0).
  { pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia. }
  destruct(CanonicalConstructorDomains.checked cval env psi(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np
    (cv_type cv)crest fields _(StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    noFree noBound canon ltac:(rewrite names;exact reading)images)
    as[params[body[raw[leaf[paramStrip[fieldStrip rawFit]]]]]].
  exists params,body,raw,leaf;split;[exact paramStrip|split;[rewrite <-fieldCount;exact fieldStrip|]].
  intro xs;pose proof(rawFit base xs)as fit.
  rewrite names,(StoredConstructorImage.parameters C M H datum psi base ps _ np count)in fit.
  rewrite fit.
  rewrite(NestedFrozenFields.canonical(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
    (StoredFormerSyntax.frozen env cval datum syntax)crest(np+StoredLfpDatum.members datum)fields _
    (StoredConstructorReading.canonical_resolved C M H datum env c j cv np nf entry crest canon)reading psi _ xs).
  apply(fitting base ps _ count sat);exact(Tuples.lfpTuple_mem C M H _ _ _ _).
Qed.
End Fields.
End StoredConstructorRawFields.
Print Assumptions StoredConstructorRawFields.checked.
