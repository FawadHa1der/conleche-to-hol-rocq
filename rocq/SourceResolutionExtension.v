(** Raw installed metadata survives constant extensions once old lookups
    and every previously visible projection entry are retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Semantics BlockInstall ResolvedReading SourceTablePresence BlockProjectionScopes
  SourceResolveStored SourceResolveSyntax SourceResolveMajor SourceInstalledResolution TemporaryConstructorTargets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolutionExtension.
Module R:=SourceInstalledResolution.
Module RS:=SourceResolveStored.
Lemma projection_back:forall env next,ResolvedReading.LookupExt env next->env_tables next=env_tables env->
  SourceTablePresence.Holds env->forall n i entry,Env_findProj next n i=Some entry->Env_findProj env n i=Some entry.
Proof.
  intros env next lookup tables presence n i entry hf;unfold Env_findProj,Env_findTable in *;rewrite tables in hf.
  destruct(Env_find next n);[|discriminate];destruct(find_table(env_tables env)n)as[tbl|]eqn:ht;[|discriminate].
  destruct(presence tbl(BlockProjectionScopes.table_found _ _ _ ht))as[ci hc].
  rewrite(SourceTablePresence.table_name _ _ _ ht)in hc;rewrite hc;exact hf.
Qed.
Lemma presence:forall env next,ResolvedReading.LookupExt env next->env_tables next=env_tables env->
  SourceTablePresence.Holds env->SourceTablePresence.Holds next.
Proof.
  intros env next lookup tables old tbl hin;rewrite tables in hin;destruct(old tbl hin)as[ci hc].
  exists ci;exact(lookup _ _ hc).
Qed.
Lemma old_heads:forall env next,ResolvedReading.LookupExt env next->R.Holds env->forall name cv mi rp rules,
  Env_find env name=Some(CIRec cv mi rp rules)->SourceResolveMajor.Heads next rules.
Proof.
  intros env next lookup old name cv mi rp rules hold rule hin heta ctor np nf T us former caps hc ht hT.
  destruct(R.eta_constructors env old name cv mi rp rules hold rule hin heta)as[ctor0[np0[nf0 hc0]]].
  pose proof(lookup _ _ hc0)as retained;rewrite hc in retained;inversion retained;subst ctor0 np0 nf0.
  pose proof(TemporaryConstructorTargets.head _ env(TemporaryConstructorTargets.pi_result _ env
    (RS.types env(R.stored env old)_ _ hc0)))as hresolved.
  cbn[toConstantVal]in hresolved;rewrite ht in hresolved.
  destruct(ResolvedReading.resolved_find env T hresolved)as[ci hci].
  pose proof(lookup _ _ hci)as hnext;rewrite hT in hnext;inversion hnext;subst ci.
  apply(ResolvedReading.resolved_extend env next lookup).
  exact(R.heads env old name cv mi rp rules hold rule hin heta ctor np nf T us former caps hc0 ht hci).
Qed.
End SourceResolutionExtension.
Print Assumptions SourceResolutionExtension.old_heads.
