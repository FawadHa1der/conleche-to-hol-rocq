(** Persistent state used by the actual general declaration fold. Semantic
    checker laws, raw syntax support and opaque reduce identities are kept
    separately, since semantic denotation does not imply raw resolution. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreKnot SourceKnot SourceIndex CachedExecutable CachedSound
  SourceInstalledInvariant SourceInstalledResolution SourceReduceInvariant CachedInstalledFoundation
  SourceKnotResolution SourceResolveStored SourceResolveCapabilities.
Unset Implicit Arguments.
Module SourceFoundation.
Import BlockInstallation.
Module I:=SourceInstalledInvariant.
Module R:=SourceInstalledResolution.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Holds(env:Env)(model:EnvModel env):Prop:={
  semantic:I.Holds C M H env model;
  resolution:R.Holds env;
  reduce:SourceReduceInvariant.Certified env model
}.
Lemma empty:Holds Env_empty(@EnvModel_empty V ST).
Proof. constructor;[exact(I.empty C M H)|exact R.empty|exact SourceReduceInvariant.empty]. Qed.
Theorem pure:forall env model,Holds env model->forall phi fuel mode,verifiedChecks mode=true->
  SourceKnot.Sound env model phi(CoreKnot.pureKnot mode fuel).
Proof. intros env model old;exact(I.core C M H env model(semantic env model old)). Qed.
Theorem cached:forall env model,Holds env model->forall phi mode fuel,verifiedChecks mode=true->
  CachedSound.Sound env model phi mode(CachedExecutable.knot mode(SourceIndex.make env)fuel).
Proof. intros env model old;exact(CachedInstalledFoundation.invariant C M H env model(semantic env model old)). Qed.
Theorem whnf_resolves:forall env model,Holds env model->forall fuel mode d e nf,
  opWhnf(CoreKnot.opsAt mode fuel)env d e=ret nf->constsResolve env e=true->constsResolve env nf=true.
Proof.
  intros env model old;pose proof(resolution env model old)as raw;pose proof(semantic env model old)as sem.
  exact(SourceKnotResolution.whnf env(SourceResolveStored.types env(R.stored env raw))
    (SourceResolveStored.values env(R.stored env raw))(SourceResolveStored.rules env(R.stored env raw))
    (R.projections env raw)(R.heads env raw)
    (SourceResolveCapabilities.certified env model(I.structural C M H env model sem)(I.wf C M H env model sem))).
Qed.
End Foundation.
End SourceFoundation.
Print Assumptions SourceFoundation.cached.
Print Assumptions SourceFoundation.whnf_resolves.
