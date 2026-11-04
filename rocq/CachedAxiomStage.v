(** The complete immediate cached axiom arm. Quot.sound is compared before
    the ordinary header checks; all other branches share the actual cached
    type check and retain the source's pin and rejection priority. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax BasisSyntax BlockInstall CoreReduction CoreKnot SourceIndex
  SourceAxiomPins SourceTrustStage SourceInductiveStage SourceCheckDecl
  CachedState CachedInvariant CachedFramedCalls CachedDeclarationChecks CachedCheckedValues
  CachedIndexedValues CachedQuotientStage CachedAxiomPins.
Unset Implicit Arguments.
Module CachedAxiomStage.
Import BlockInstallation CachedState CachedDeclarationChecks CachedInvariant.
Module A:=SourceAxiomPins.
Module T:=SourceTrustStage.
Definition tail fe cv:Result SourceIndex.Indexed:=
  if CachedAxiomPins.standard fe cv then ret(SourceIndex.push fe(CIAxiom cv))else
  if Name_eqb(cv_name cv)T.trustCompilerName then
    if CachedAxiomPins.trustCompiler fe cv then ret(SourceIndex.push fe(CIAxiom cv))
    else fail Unsupported CoreReductionUnsupported
  else if Name_eqb(cv_name cv)T.ofReduceNatName ||Name_eqb(cv_name cv)T.ofReduceBoolName then
    if CachedAxiomPins.ofReduce fe cv then ret(SourceIndex.push fe(CIAxiom cv))
    else fail Unsupported CoreReductionUnsupported
  else if Name_eqb(cv_name cv)A.propextName ||Name_eqb(cv_name cv)A.choiceName then
    fail Unsupported CoreReductionUnsupported
  else if Name_eqb(cv_name cv)sorryAxName then ret fe
  else fail Unsupported CoreReductionUnsupported.
Definition check r fe cv:CheckCM SourceIndex.Indexed:=
  if Name_eqb(cv_name cv)quotSoundName then CachedQuotientStage.sound fe cv else
  bindC(CachedIndexedValues.constant r fe cv)(fun _=>lift(tail fe cv)).
Definition pureTail env cv:Result Env:=
  if A.stdAxiomOk env cv then ret(BasisSyntax.addConstant(CIAxiom cv)env)else
  if Name_eqb(cv_name cv)T.trustCompilerName then
    if T.trustCompilerOk env cv then ret(BasisSyntax.addConstant(CIAxiom cv)env)
    else fail Unsupported CoreReductionUnsupported
  else if Name_eqb(cv_name cv)T.ofReduceNatName ||Name_eqb(cv_name cv)T.ofReduceBoolName then
    if T.ofReduceAxOk env cv then ret(BasisSyntax.addConstant(CIAxiom cv)env)
    else fail Unsupported CoreReductionUnsupported
  else if Name_eqb(cv_name cv)A.propextName ||Name_eqb(cv_name cv)A.choiceName then
    fail Unsupported CoreReductionUnsupported
  else if Name_eqb(cv_name cv)sorryAxName then ret env
  else fail Unsupported CoreReductionUnsupported.
Theorem source_split:forall ops env cv,SourceCheckDecl.axiom ops env cv=
  if Name_eqb(cv_name cv)quotSoundName then SourceInductiveStage.quotientSound env cv else
  bind(checkConstantVal ops env cv)(fun _=>pureTail env cv).
Proof. reflexivity. Qed.
Theorem tail_reference:forall env cv,tail(SourceIndex.make env)cv=
  bind(pureTail env cv)(fun out=>ret(SourceIndex.make out)).
Proof.
  intros;unfold tail,pureTail.
  rewrite(CachedAxiomPins.standard_reference _ env(SourceIndex.make_find env)),
    (CachedAxiomPins.trust_reference _ env(SourceIndex.make_find env)),
    (CachedAxiomPins.ofReduce_reference _ env(SourceIndex.make_find env)),SourceIndex.push_make.
  destruct(A.stdAxiomOk env cv);[reflexivity|].
  destruct(Name_eqb(cv_name cv)T.trustCompilerName);
    [destruct(T.trustCompilerOk env cv);reflexivity|].
  destruct(Name_eqb(cv_name cv)T.ofReduceNatName ||Name_eqb(cv_name cv)T.ofReduceBoolName);
    [destruct(T.ofReduceAxOk env cv);reflexivity|].
  destruct(Name_eqb(cv_name cv)A.propextName ||Name_eqb(cv_name cv)A.choiceName);[reflexivity|].
  destruct(Name_eqb(cv_name cv)sorryAxName);reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem success:forall s cv fe out,CSOK mode env s->check r(SourceIndex.make env)cv s=ret(fe,out)->
  CSOK mode env out /\exists fuel env',fe=SourceIndex.make env' /\
    SourceCheckDecl.axiom(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv=ret env'.
Proof.
  intros s cv fe out hs hr;unfold check in hr;destruct(Name_eqb(cv_name cv)quotSoundName)eqn:hq.
  - rewrite CachedQuotientStage.sound_reference in hr.
    destruct(SourceInductiveStage.quotientSound env cv)as[error|env']eqn:hc;[discriminate|].
    inversion hr;subst fe out;split;[exact hs|exists 0,env';split;[reflexivity|]].
    rewrite source_split,hq;exact hc.
  - apply bind_run in hr as[[][post[hh ht]]].
    unfold CachedIndexedValues.constant in hh.
    rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh.
    destruct(CachedCheckedValues.constant mode env r calls s cv post hs hh)as[hp[frame[fuel hc]]].
    apply lift_run in ht as[ht ho];subst out;rewrite tail_reference in ht.
    destruct(pureTail env cv)as[error|env']eqn:hv;[discriminate|].
    inversion ht;subst fe;split;[exact hp|exists fuel,env';split;[reflexivity|]].
    rewrite source_split,hq,hc;exact hv.
Qed.
End Simulation.
End CachedAxiomStage.
Print Assumptions CachedAxiomStage.tail_reference.
Print Assumptions CachedAxiomStage.success.
