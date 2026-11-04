(** Every accepted immediate cached axiom constructs the source model,
    preserving the checker foundation and earlier reduce identity laws.
    The cached six-slot knot supplies the finite pure run; no independent
    recursive-query soundness hypothesis is supplied. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  SourceIndex SourcePartialInvariant SourceReduceInvariant SourceAllAxioms
  CachedState CachedInvariant CachedExecutable CachedCheckedAcceptance CachedAxiomStage.
Unset Implicit Arguments.
Module CachedAxiomAcceptance.
Import BlockInstallation CachedInvariant.
Local Opaque CoreKnot.CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->
  SourceReduceInvariant.Certified env m->forall mode fuel s cv fe out,
  verifiedChecks mode=true->CSOK mode env s->
  CachedAxiomStage.check(CachedExecutable.knot mode(SourceIndex.make env)fuel)(SourceIndex.make env)cv s=ret(fe,out)->
  CSOK mode env out /\exists env',fe=SourceIndex.make env' /\exists model:EnvModel env',
    SourcePartialInvariant.Holds C M H env' model /\SourceReduceInvariant.Certified env' model.
Proof.
  intros env m old cert mode fuel s cv fe out verified hs hr.
  pose proof(CachedCheckedAcceptance.related C M H env m old(SourceIndex.make env)
    (SourceIndex.make_find env)(SourceIndex.make_table env)mode fuel)as calls.
  destruct(CachedAxiomStage.success mode env _ calls s cv fe out hs hr)as[ho[f[env'[hf hc]]]].
  destruct(SourceAllAxioms.step C M H f mode verified env m cv env' old cert hc)as[model hm].
  split;[exact ho|exists env';split;[exact hf|exists model;exact hm]].
Qed.
End Foundation.
End CachedAxiomAcceptance.
Print Assumptions CachedAxiomAcceptance.installed.
