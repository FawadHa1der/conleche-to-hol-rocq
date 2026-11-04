(** Complete cached native-definition acceptance constructs the actual
    value model, structural and WF laws, and preserves reduce identities. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  SourceIndex SourcePartialInvariant SourceReduceInvariant SourceTrackedValues
  CachedState CachedInvariant CachedExecutable CachedCheckedAcceptance CachedNatDefinitionStage.
Unset Implicit Arguments.
Module CachedNatAcceptance.
Import BlockInstallation CachedInvariant.
Local Opaque CoreKnot.CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->
  SourceReduceInvariant.Certified env m->forall mode fuel pins s cv value hint fe out,
  verifiedChecks mode=true->CSOK mode env s->
  CachedNatDefinitionStage.check(CachedExecutable.knot mode(SourceIndex.make env)fuel)pins(SourceIndex.make env)cv value hint s=ret(fe,out)->
  CSOK mode env out/\exists env',fe=SourceIndex.make env'/\exists model:EnvModel env',
    SourcePartialInvariant.Holds C M H env' model/\SourceReduceInvariant.Certified env' model.
Proof.
  intros env m old cert mode fuel pins s cv value hint fe out verified hs hr.
  pose proof(CachedCheckedAcceptance.related C M H env m old(SourceIndex.make env)
    (SourceIndex.make_find env)(SourceIndex.make_table env)mode fuel)as calls.
  destruct(CachedNatDefinitionStage.success mode env _ calls(SourcePartialInvariant.scoped C M H env m old)
    pins s cv value hint fe out hs hr)as[ho[hf[f hc]]].
  destruct(SourceTrackedValues.definition C M H f mode verified env m old cert pins cv value hint
    (mkEnv(CIDefn cv value hint::env_consts env)(env_tables env))hc)as[model hm].
  split;[exact ho|exists(mkEnv(CIDefn cv value hint::env_consts env)(env_tables env));split].
  - rewrite hf;apply SourceIndex.push_make.
  - exists model;exact hm.
Qed.
End Foundation.
End CachedNatAcceptance.
Print Assumptions CachedNatAcceptance.installed.
