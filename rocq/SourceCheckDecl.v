(** The complete pure source declaration dispatcher and left-to-right fold.
    Every executable arm follows Kernel/CheckDecl.lean. Soundness of general
    inductive and pinned-axiom installation is a separate model obligation;
    the legacy Frontend dispatcher is not called here. Error sites abstract
    display strings while preserving Invalid/Unsupported/Internal/Exhausted. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BasisSyntax BlockInstall NatDefinitionStage
  SourceValues SourcePins SourceBasisStage SourceInductiveStage SourceAxiomPins SourceTrustStage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckDecl.
Import BlockInstallation.
Module A:=SourceAxiomPins.
Module T:=SourceTrustStage.
Definition axiom ops env cv : Result Env:=
  if Name_eqb(cv_name cv)quotSoundName then SourceInductiveStage.quotientSound env cv else
  checkConstantVal ops env cv;;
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
Definition check(mode:CheckMode)ops pins env d : Result Env:=match d with
  | DeclDefn cv value hint=>NatDefinitionStage.check ops pins env cv value hint
  | DeclThm cv value=>checkConstantVal ops env cv;;SourceValues.checkThmVal ops env cv value
  | DeclOpaque cv value=>T.opaque ops env cv value
  | DeclAxiom cv=>axiom ops env cv
  | DeclBasis kind=>SourceBasisStage.check env kind
  | DeclInd block np=>SourceInductiveStage.inductive ops env block np
  | DeclQuot k cv=>SourceInductiveStage.quotient env k cv end.
Fixpoint fold mode ops pins env ds : Result Env:=match ds with
  | []=>ret env|d::rest=>env'<-check mode ops pins env d;;fold mode ops pins env' rest end.
Definition checkDeclsPure mode ops pins ds:=fold mode ops pins Env_empty ds.
Theorem theorem_run : forall mode ops pins env cv value out,
  check mode ops pins env(DeclThm cv value)=ret out ->
  checkConstantVal ops env cv=ret tt /\SourceValues.checkThmVal ops env cv value=ret out.
Proof. intros mode ops pins env cv value out h;apply bind_ok in h as[[][hc hv]];auto. Qed.
Theorem opaque_run : forall mode ops pins env cv value out,
  check mode ops pins env(DeclOpaque cv value)=ret out ->
  checkConstantVal ops env cv=ret tt /\SourceValues.checkOpaqueVal ops env cv value=ret out /\
  (Name_mem(cv_name cv)T.reduceOpNames=true ->T.checkReducePin ops env out(cv_name cv)value=ret tt).
Proof. intros;apply T.opaque_run;assumption. Qed.
Theorem skipped_sorry : forall mode ops pins env cv out,cv_name cv=sorryAxName ->
  check mode ops pins env(DeclAxiom cv)=ret out ->out=env /\checkConstantVal ops env cv=ret tt.
Proof.
  intros mode ops pins env cv out hn h;cbn[check]in h;unfold axiom in h;rewrite hn in h.
  change((checkConstantVal ops env cv;;
    if A.stdAxiomOk env cv then ret(BasisSyntax.addConstant(CIAxiom cv)env)else ret env)=ret out)in h.
  assert(hstd:A.stdAxiomOk env cv=false)by(unfold A.stdAxiomOk;rewrite hn;reflexivity).
  rewrite hstd in h;apply bind_ok in h as[[][hc he]];inversion he;subst out;split;[reflexivity|exact hc].
Qed.
Theorem fold_app : forall mode ops pins left right env,
  fold mode ops pins env(left++right)=bind(fold mode ops pins env left)(fun out=>fold mode ops pins out right).
Proof.
  intros mode ops pins left;induction left as[|d ds ih];intros right env;[reflexivity|].
  cbn[app fold];destruct(check mode ops pins env d);[reflexivity|apply ih].
Qed.
End SourceCheckDecl.
Print Assumptions SourceCheckDecl.skipped_sorry.
Print Assumptions SourceCheckDecl.fold_app.
