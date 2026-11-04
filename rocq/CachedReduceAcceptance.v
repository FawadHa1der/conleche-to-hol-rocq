(** Cached reduce* opaques install their checked value and establish the
    persistent identity law consumed by subsequent ofReduce axioms. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  SourceIndex SourcePartialInvariant SourceReduceInvariant SourceTrackedValues
  CachedState CachedInvariant CachedExecutable CachedCheckedAcceptance CachedReduceStage.
Unset Implicit Arguments.
Module CachedReduceAcceptance.
Import BlockInstallation CachedInvariant.
Local Opaque CoreKnot.CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->
  SourceReduceInvariant.Certified env m->forall mode fuel s cv value fe out,
  verifiedChecks mode=true->CSOK mode env s->
  CachedReduceStage.check(CachedExecutable.knot mode(SourceIndex.make env)fuel)(SourceIndex.make env)cv value s=ret(fe,out)->
  CSOK mode env out /\exists env',fe=SourceIndex.make env' /\exists model:EnvModel env',
    SourcePartialInvariant.Holds C M H env' model /\SourceReduceInvariant.Certified env' model.
Proof.
  intros env m old cert mode fuel s cv value fe out verified hs hr.
  pose proof(CachedCheckedAcceptance.related C M H env m old(SourceIndex.make env)
    (SourceIndex.make_find env)(SourceIndex.make_table env)mode fuel)as calls.
  destruct(CachedReduceStage.success mode env _ calls s cv value fe out hs hr)as[ho[hf[f hc]]].
  destruct(SourceTrackedValues.opaque C M H f mode verified env m old cert cv value
    (mkEnv(CIAxiom cv::env_consts env)(env_tables env))hc)as[model hm].
  split;[exact ho|exists(mkEnv(CIAxiom cv::env_consts env)(env_tables env));split].
  - rewrite hf;apply SourceIndex.push_make.
  - exists model;exact hm.
Qed.
End Foundation.
End CachedReduceAcceptance.
Print Assumptions CachedReduceAcceptance.installed.
