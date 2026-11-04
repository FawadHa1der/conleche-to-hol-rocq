(** Actual cached basis installation constructs the primitive-foundation
    model and retains the basis-backed checker invariant. The quotient arm
    includes its Eq dependency and all five source quotient declarations. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall SourceIndex
  SourcePartialInvariant CachedState CachedBasisStage.
Unset Implicit Arguments.
Module CachedBasisAcceptance.
Import BlockInstallation.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->forall kind s fe out,
  CachedBasisStage.check(SourceIndex.make env)kind s=ret(fe,out)->
  out=s /\exists env',fe=SourceIndex.make env' /\exists model:EnvModel env',SourcePartialInvariant.Holds C M H env' model.
Proof.
  intros env m old kind s fe out hr;destruct(CachedBasisStage.success env kind s fe out hr)as[hs[env'[he hc]]].
  destruct(SourcePartialInvariant.basis C M H env m old kind env' hc)as[model hm].
  split;[exact hs|exists env';split;[exact he|exists model;exact hm]].
Qed.
End Foundation.
End CachedBasisAcceptance.
Print Assumptions CachedBasisAcceptance.installed.
