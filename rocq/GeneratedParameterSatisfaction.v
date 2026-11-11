(** The actual generated prefix contains the checked parameter opening.
    Its fitted values therefore satisfy that opening's exact canonical
    context after the motive/minor values are removed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatTeleAcc HoleMono CtorReturn FieldInvariants
  SourceVariableBindings OpenCanonicalContext GeneratedRecursorTypeReading PrefixParameterValues.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedParameterSatisfaction.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem satisfied:forall g pre e tail,
  prefixBinders g=Some pre->hasFvar e=false->bvarBound e=0->
  (forall rho,WellDenoted cval env phi rho e /\IsTy(interp cval env phi rho e))->
  openPisAtFvars(genNumParams g)e 0=Some(genParams g,tail)->forall values base,
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  genNumParams g<=length values /\
  Sat cval env phi(SourceVariableBindings.ContextOf(genParams g))
    (HoleMonotonicity.consList(firstn(genNumParams g)values)base).
Proof.
  intros g pre e tail prefix closed bounded typed opened values base fit.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ opened))as count.
  unfold prefixBinders in prefix;destruct(optionMapM _ _)as[slots|]eqn:slot_types;try discriminate.
  inversion prefix;subst pre.
  rewrite GeneratedRecursorTypeReading.fields_append in fit;cbn[Nat.add]in fit.
  pose proof(PrefixParameterValues.fit_firstn C M H cval env phi _ _ base values fit)as parameters.
  rewrite ConstructorFieldInvariants.readFields_length,length_map,count in parameters.
  split.
  - pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fit)as width.
    rewrite length_app,ConstructorFieldInvariants.readFields_length,length_map,count in width;lia.
  - exact(proj2(OpenCanonicalContext.parameters cval env phi(genNumParams g)e(genParams g)tail
      closed bounded typed opened base(firstn(genNumParams g)values)parameters)).
Qed.
End Parameters.
End GeneratedParameterSatisfaction.
Print Assumptions GeneratedParameterSatisfaction.satisfied.
