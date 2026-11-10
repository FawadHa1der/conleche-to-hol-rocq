(** Exact semantic reading of a stored projection body after the source's
    level substitution and major/parameter bulk substitution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping SourceFrame CoreInference CachedStoredFrames SourceBulkReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProjectionReading.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition body entry us:=instantiateLevels(pe_levelParams entry)us(pe_body entry).
Definition bodyFrame(ps:list V)(major:V)(rho:nat->V):=
  SourceBulkReading.prefix(major::rev ps)rho.
Lemma bound_values:forall args e d,Frame d e->Forall(Frame d)args->
  Forall(fun v=>bvarBound v=0)(e::rev args).
Proof.
  intros args e d he ha;constructor;[exact(proj1(proj2 he))|].
  apply Forall_rev;rewrite Forall_forall in *;intros a hi;exact(proj1(proj2(ha a hi))).
Qed.
Theorem reading:forall entry us args e d rho,hasFvar(pe_body entry)=false->Frame d e->Forall(Frame d)args->
  interp cval env phi rho(readAt d(CoreInference.typeAt entry us args e))=
  interp cval env phi(bodyFrame(map(fun a=>interp cval env phi rho(readAt d a))args)
    (interp cval env phi rho(readAt d e))rho)(body entry us).
Proof.
  intros entry us args e d rho hf he ha;unfold CoreInference.typeAt.
  rewrite SourceBulkReading.reading_zero;[|rewrite CachedStoredFrames.levels_fvar;exact hf|exact(bound_values args e d he ha)].
  cbn[map];rewrite map_rev;reflexivity.
Qed.
Theorem denotation:forall entry us args e d rho,hasFvar(pe_body entry)=false->Frame d e->Forall(Frame d)args->
  WellDenoted cval env phi rho(readAt d e)->Forall(fun a=>WellDenoted cval env phi rho(readAt d a))args->
  (WellDenoted cval env phi rho(readAt d(CoreInference.typeAt entry us args e)) <->
   WellDenoted cval env phi(bodyFrame(map(fun a=>interp cval env phi rho(readAt d a))args)
    (interp cval env phi rho(readAt d e))rho)(body entry us)).
Proof.
  intros entry us args e d rho hf he ha hw hargs;unfold CoreInference.typeAt.
  rewrite SourceBulkReading.denotation_zero;[|rewrite CachedStoredFrames.levels_fvar;exact hf|exact(bound_values args e d he ha)|constructor;[exact hw|apply Forall_rev;exact hargs]].
  cbn[map];rewrite map_rev;reflexivity.
Qed.
End Reading.
End SourceProjectionReading.
Print Assumptions SourceProjectionReading.denotation.
