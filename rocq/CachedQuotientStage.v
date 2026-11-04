(** The parsed cached quotient records: exact pin checks, the QType
    installation of the entire quotient basis, and the identity arms for
    the remaining records. The incoming cache state is retained exactly. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  SourceCanon SourcePins SourceIndex SourceInductiveStage SourcePartialInvariant
  CachedState CachedBasisStage.
Unset Implicit Arguments.
Module CachedQuotientStage.
Import BlockInstallation CachedState.
Definition check fe k cv:CheckCM SourceIndex.Indexed:=
  if SourcePins.quotPinHit k cv then
    match k with QType=>CachedBasisStage.check fe BasisQuot|_=>retC fe end
  else CachedDeclarationChecks.CachedDeclarationChecks.lift(fail Unsupported FormerTelescope).
Definition sound fe cv:CheckCM SourceIndex.Indexed:=
  if SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.BasisSyntax.quotSoundRaw then retC fe
  else CachedDeclarationChecks.CachedDeclarationChecks.lift(fail Unsupported FormerTelescope).
Theorem reference:forall env k cv s,check(SourceIndex.make env)k cv s=
  bind(SourceInductiveStage.quotient env k cv)(fun out=>ret(SourceIndex.make out,s)).
Proof.
  intros;unfold check,SourceInductiveStage.quotient;destruct(SourcePins.quotPinHit k cv);
    [destruct k;try reflexivity;apply CachedBasisStage.reference|reflexivity].
Qed.
Theorem sound_reference:forall env cv s,sound(SourceIndex.make env)cv s=
  bind(SourceInductiveStage.quotientSound env cv)(fun out=>ret(SourceIndex.make out,s)).
Proof.
  intros;unfold sound,SourceInductiveStage.quotientSound;
    destruct(SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.BasisSyntax.quotSoundRaw);reflexivity.
Qed.
Theorem success:forall env k cv s fe out,check(SourceIndex.make env)k cv s=ret(fe,out)->
  out=s /\exists env',fe=SourceIndex.make env' /\SourceInductiveStage.quotient env k cv=ret env'.
Proof.
  intros env k cv s fe out hr;rewrite reference in hr;
    destruct(SourceInductiveStage.quotient env k cv)as[error|env']eqn:hc;
    [discriminate|inversion hr;subst;split;[reflexivity|exists env';auto]].
Qed.
Theorem sound_success:forall fe cv s next out,sound fe cv s=ret(next,out)->next=fe /\out=s.
Proof.
  intros;unfold sound in H;destruct(SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.BasisSyntax.quotSoundRaw);
    [inversion H;auto|discriminate].
Qed.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->forall k cv s fe out,
  check(SourceIndex.make env)k cv s=ret(fe,out)->
  out=s /\exists env',fe=SourceIndex.make env' /\exists model:EnvModel env',SourcePartialInvariant.Holds C M H env' model.
Proof.
  intros env m old k cv s fe out hr;destruct(success env k cv s fe out hr)as[hs[env'[he hc]]].
  destruct(SourceInductiveStage.quotient_model C M H env m old k cv env' hc)as[model hm].
  split;[exact hs|exists env';split;[exact he|exists model;exact hm]].
Qed.
End Foundation.
End CachedQuotientStage.
Print Assumptions CachedQuotientStage.reference.
Print Assumptions CachedQuotientStage.installed.
