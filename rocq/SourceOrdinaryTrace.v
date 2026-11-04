(** Model construction for arbitrary successful ordinary declaration traces.
    Every transition records the actual source type/value/native stages.
    Basis and inductive declaration transitions are separate obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BasisSyntax
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues NatDefinitionStage NatWfChecks
  EnvironmentGrowth SourceBasisEnvironment SourceOrdinaryInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOrdinaryTrace.
Import BlockInstallation CoreReduction CoreKnot.
Module BE:=SourceBasisEnvironment.
Section Traces.
Variable(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Inductive Accepted:list Declaration->Env->Prop:=
  | empty:Accepted[]BE.env
  | definition:forall ds env cv value hint env',Accepted ds env ->
      NatDefinitionStage.check ops pins env cv value hint=ret env' ->
      Accepted(ds++[DeclDefn cv value hint])env'
  | opaque:forall ds env cv value env',Accepted ds env ->
      checkConstantVal ops env cv=ret tt ->SourceValues.checkOpaqueVal ops env cv value=ret env' ->
      Accepted(ds++[DeclOpaque cv value])env'
  | theorem:forall ds env cv value env',Accepted ds env ->
      checkConstantVal ops env cv=ret tt ->SourceValues.checkThmVal ops env cv value=ret env' ->
      Accepted(ds++[DeclThm cv value])env'.
Section Model.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Hypothesis verified:verifiedChecks mode=true.
Theorem model : forall ds env,Accepted ds env ->
  exists m:EnvModel env,@SourceOrdinaryInvariant.Holds V C M H env m.
Proof.
  intros ds env h;induction h as[|ds env cv value hint env' old ih hr|
    ds env cv value env' old ih hc hr|ds env cv value env' old ih hc hr].
  - exists(@BE.model V C M H);exact(@SourceOrdinaryInvariant.basis V C M H).
  - destruct ih as[m hm].
    destruct(@SourceOrdinaryInvariant.definition V C M H env m hm fuel mode pins cv value hint env' verified hr)
      as[out hout];exists out;exact hout.
  - destruct ih as[m hm];destruct(SourceValues.opaque_run ops env cv value env' hr)as[hh ->].
    destruct(@SourceOrdinaryInvariant.other_value V C M H env m hm fuel mode cv value(CIAxiom cv)
      verified eq_refl eq_refl eq_refl hc hh)as[out hout];exists out;exact hout.
  - destruct ih as[m hm];destruct(SourceValues.theorem_run ops env cv value env' hr)as[hh[-> rest]].
    destruct(@SourceOrdinaryInvariant.other_value V C M H env m hm fuel mode cv value(CIThm cv)
      verified eq_refl eq_refl eq_refl hc hh)as[out hout];exists out;exact hout.
Qed.
Theorem checker : forall ds env,Accepted ds env ->exists m:EnvModel env,
  forall phi fuel' mode',verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' fuel').
Proof.
  intros ds env h;destruct(model ds env h)as[m hm];exists m.
  exact(@SourceOrdinaryInvariant.core V C M H env m hm).
Qed.
Theorem no_false : forall ds env ci,Accepted ds env ->In ci(env_consts env) ->
  cv_type(toConstantVal ci)=EConst falseName[] ->False.
Proof.
  intros ds env ci h hin ht;destruct(model ds env h)as[m hm].
  pose proof(@em_mem V ST env m ci hin(fun _=>0)(fun _=>SetTheory.empty))as[_ hmem].
  rewrite ht in hmem;cbn[interp]in hmem.
  pose proof(proj1(EnvironmentGrowth.grows_find_value
    (@SourceOrdinaryInvariant.growth V C M H env m hm)falseName
    (ci:=BasisSyntax.falseRaw)eq_refl))as hfalse.
  rewrite hfalse in hmem.
  rewrite(@em_false_empty V ST env m BasisSyntax.falseRaw _ hfalse)in hmem.
  exact(not_mem_empty hmem).
Qed.
End Model.
End Traces.
End SourceOrdinaryTrace.
Print Assumptions SourceOrdinaryTrace.checker.
Print Assumptions SourceOrdinaryTrace.no_false.
