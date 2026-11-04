(** Models for source basis/value stage traces starting at the empty environment.
    These are execution witnesses, not a replacement executable dispatcher.
    General inductives, pinned axioms and cached/frontend correspondence remain separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend BasisSyntax
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues NatDefinitionStage NatWfChecks
  EnvironmentGrowth SourceBasisStage SourcePartialInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePartialTrace.
Import BlockInstallation CoreReduction CoreKnot.
Module BS:=SourceBasisStage.
Section Traces.
Variable(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Inductive Accepted:list Declaration->Env->Prop:=
  | empty:Accepted[]Env_empty
  | basis:forall ds env kind env',Accepted ds env ->BS.check env kind=ret env' ->
      Accepted(ds++[DeclBasis kind])env' 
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
  exists m:EnvModel env,@SourcePartialInvariant.Holds V C M H env m.
Proof.
  intros ds env h;induction h as[|ds env kind env' old ih hr|ds env cv value hint env' old ih hr|
    ds env cv value env' old ih hc hr|ds env cv value env' old ih hc hr].
  - exists(@EnvModel_empty V ST);exact(@SourcePartialInvariant.empty V C M H).
  - destruct ih as[m hm];destruct(@SourcePartialInvariant.basis V C M H env m hm kind env' hr)as[out hout].
    exists out;exact hout.
  - destruct ih as[m hm].
    destruct(@SourcePartialInvariant.definition V C M H env m hm fuel mode pins cv value hint env' verified hr)
      as[out hout];exists out;exact hout.
  - destruct ih as[m hm];destruct(SourceValues.opaque_run ops env cv value env' hr)as[hh ->].
    destruct(@SourcePartialInvariant.other_value V C M H env m hm fuel mode cv value(CIAxiom cv)
      verified eq_refl eq_refl eq_refl hc hh)as[out hout];exists out;exact hout.
  - destruct ih as[m hm];destruct(SourceValues.theorem_run ops env cv value env' hr)as[hh[-> rest]].
    destruct(@SourcePartialInvariant.other_value V C M H env m hm fuel mode cv value(CIThm cv)
      verified eq_refl eq_refl eq_refl hc hh)as[out hout];exists out;exact hout.
Qed.
Theorem checker : forall ds env,Accepted ds env ->exists m:EnvModel env,
  forall phi fuel' mode',verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' fuel').
Proof.
  intros ds env h;destruct(model ds env h)as[m hm];exists m.
  exact(@SourcePartialInvariant.core V C M H env m hm).
Qed.
Theorem no_false : forall ds env ci,Accepted ds env ->In ci(env_consts env) ->
  cv_type(toConstantVal ci)=EConst falseName[] ->False.
Proof.
  intros ds env ci h hin ht;destruct(model ds env h)as[m hm].
  pose proof(@em_mem V ST env m ci hin(fun _=>0)(fun _=>SetTheory.empty))as[hw hmem].
  rewrite ht in hw,hmem;cbn[WellDenoted interp]in hw,hmem.
  destruct hw as[fc[hf hl]];rewrite hf in hmem.
  rewrite(@em_false_empty V ST env m fc _ hf)in hmem.
  exact(not_mem_empty hmem).
Qed.
End Model.
End Traces.
End SourcePartialTrace.
Print Assumptions SourcePartialTrace.checker.
Print Assumptions SourcePartialTrace.no_false.
