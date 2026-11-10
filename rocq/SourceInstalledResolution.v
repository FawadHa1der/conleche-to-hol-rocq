(** Raw name support accompanies semantic installed-environment evidence.
    Selected eta rules name constructors already present, so loading later
    packages cannot activate a previously unresolved rescue target. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Semantics EnvExtend BlockInstall IotaExecution
  ResolvedReading SourceOrdinaryShape SourceResolveSyntax SourceResolveStored SourceResolveMajor
  SourceTablePresence TemporaryConstructorTargets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledResolution.
Import BlockInstallation.
Module RS:=SourceResolveStored.
Definition EtaConstructors env:=forall name cv mi rp rules,Env_find env name=Some(CIRec cv mi rp rules)->
  forall rule,In rule rules->rr_eta rule=true->exists ctor np nf,Env_find env(rr_ctor rule)=Some(CICtor ctor np nf).
Record Holds env:Prop:={
  stored:RS.Stored env;
  eta_constructors:EtaConstructors env;
  heads:SourceResolveMajor.Installed env;
  projections:SourceResolveSyntax.Projections env
}.
Lemma empty:Holds Env_empty.
Proof. constructor;[apply RS.empty|intros name cv mi rp rules hf;discriminate|intros name cv mi rp rules hf;discriminate|intros n i entry hf;discriminate]. Qed.
Definition RecursorsBackOrSilent env next:=forall name cv mi rp rules,
  Env_find next name=Some(CIRec cv mi rp rules)->
  Env_find env name=Some(CIRec cv mi rp rules) \/Forall(fun rule=>rr_eta rule=false)rules.
Lemma eta_transfer:forall env next,ResolvedReading.LookupExt env next->EtaConstructors env->
  RecursorsBackOrSilent env next->EtaConstructors next.
Proof.
  intros env next lookup targets back name cv mi rp rules hf rule hin heta.
  destruct(back name cv mi rp rules hf)as[hold|silent].
  - destruct(targets name cv mi rp rules hold rule hin heta)as[ctor[np[nf hc]]].
    exists ctor,np,nf;exact(lookup _ _ hc).
  - pose proof(proj1(Forall_forall _ _)silent rule hin)as hfalse;change(rr_eta rule=false)in hfalse;rewrite heta in hfalse;discriminate.
Qed.
Lemma heads_transfer:forall env next,ResolvedReading.LookupExt env next->RS.Stored env->
  EtaConstructors env->SourceResolveMajor.Installed env->RecursorsBackOrSilent env next->
  SourceResolveMajor.Installed next.
Proof.
  intros env next lookup store targets old back name cv mi rp rules hf rule hin heta ctor np nf T us former caps hc ht hT.
  destruct(back name cv mi rp rules hf)as[hold|silent].
  - destruct(targets name cv mi rp rules hold rule hin heta)as[ctor0[np0[nf0 hc0]]].
    pose proof(lookup _ _ hc0)as hretained;rewrite hc in hretained;inversion hretained;subst ctor0 np0 nf0.
    pose proof(TemporaryConstructorTargets.head _ env(TemporaryConstructorTargets.pi_result _ env(RS.types env store _ _ hc0)))as hresolved.
    cbn[toConstantVal]in hresolved;rewrite ht in hresolved.
    destruct(ResolvedReading.resolved_find env T hresolved)as[ci hci].
    pose proof(lookup _ _ hci)as hnext;rewrite hT in hnext;inversion hnext;subst ci.
    apply(ResolvedReading.resolved_extend env next lookup).
    exact(old name cv mi rp rules hold rule hin heta ctor np nf T us former caps hc0 ht hci).
  - pose proof(proj1(Forall_forall _ _)silent rule hin)as hfalse;change(rr_eta rule=false)in hfalse;rewrite heta in hfalse;discriminate.
Qed.
Theorem extend:forall env next,ResolvedReading.LookupExt env next->Holds env->RS.Stored next->
  RecursorsBackOrSilent env next->
  (forall n i entry,Env_findProj next n i=Some entry->Env_findProj env n i=Some entry)->Holds next.
Proof.
  intros env next lookup old store back projs;constructor.
  - exact store.
  - exact(eta_transfer env next lookup(eta_constructors env old)back).
  - exact(heads_transfer env next lookup(stored env old)(eta_constructors env old)(heads env old)back).
  - intros n i entry hf;apply(RS.expression env next).
    + intros c hr;exact(ResolvedReading.resolved_extend env next lookup c hr).
    + exact(projections env old n i entry(projs n i entry hf)).
Qed.
Theorem ordinary:forall env ci,Env_find env(ci_name ci)=None->SourceOrdinaryShape.dataInfo ci=false->
  SourceTablePresence.Holds env->Holds env->RS.Info env ci->Holds(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci fresh ordinary presence old info;apply(extend env).
  - intros n found hf;exact(proj2(Env_find_prepend_other fresh hf)).
  - exact old.
  - exact(RS.cons env ci(stored env old)info).
  - intros name cv mi rp rules hf;destruct(Env_find_prepend_inv env ci _ name hf)as[[he hc]|[he hc]].
    + subst ci;discriminate.
    + left;exact hc.
  - intros n i entry hf;rewrite(SourceTablePresence.projections_cons env ci presence fresh)in hf;exact hf.
Qed.
End SourceInstalledResolution.
Print Assumptions SourceInstalledResolution.ordinary.
