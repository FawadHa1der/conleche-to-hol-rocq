(** Source preparation is connected to the actual pure declaration fold.
    General inductives remain the explicit Supported restriction; cached
    driver refinement is separate from this pure reference theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceKnot SourceCheckDecl SourcePreparation SourceDeclarationAcceptance.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreparedFold.
Import BlockInstallation CoreReduction CoreKnot.
Definition run mode ops pins pre ds:=SourceCheckDecl.checkDeclsPure mode ops pins(SourcePreparation.prepare pre ds).
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem checker : forall pre ds env,
  Forall SourceDeclarationAcceptance.Supported pre ->Forall SourceDeclarationAcceptance.Supported ds ->
  run mode ops pins pre ds=ret env ->exists m:EnvModel env,
    forall phi fuel' mode',verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' fuel').
Proof.
  intros pre ds env hp hd hr;exact(SourceDeclarationAcceptance.checker C M H fuel mode pins verified _ env
    (SourcePreparation.closed_property _ pre ds hp hd)hr).
Qed.
Theorem rejected : forall pre ds header value,
  Forall SourceDeclarationAcceptance.Supported pre ->Forall SourceDeclarationAcceptance.Supported ds ->
  In(DeclThm header value)ds ->cv_type header=EConst falseName[] ->
  exists error,run mode ops pins pre ds=inl error.
Proof.
  intros pre ds header value hp hd hi ht;apply(SourceDeclarationAcceptance.rejected C M H fuel mode pins verified _ header value).
  - exact(SourcePreparation.closed_property _ pre ds hp hd).
  - exact(SourcePreparation.keeps pre ds(DeclThm header value)hi).
  - exact ht.
Qed.
End Model.
End SourcePreparedFold.
Print Assumptions SourcePreparedFold.checker.
Print Assumptions SourcePreparedFold.rejected.
