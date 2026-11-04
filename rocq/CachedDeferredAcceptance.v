(** A pending check constructs the declaration's model in its original
    visibility prefix. The actual cached group is reassembled at one
    finite source fuel, retaining the theorem's proposition guard. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall CoreReduction CoreKnot
  SourceIndex SourceCheckerSplit SourceCheckDecl SourcePartialInvariant SourceReduceInvariant SourceDeclarationAcceptance
  SourceDeferredReassembly CachedState CachedInvariant CachedExecutable CachedCheckedValues CachedDeclarationSimulation
  CachedCheckedAcceptance CachedIndexedValues.
Unset Implicit Arguments.
Module CachedDeferredAcceptance.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(m:EnvModel env).
Hypothesis prefix:SourcePartialInvariant.Holds C M H env m.
Variable fe:SourceIndex.Indexed.
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis tables:forall n,SourceIndex.findTable fe n=Env_findTable env n.
Theorem source_run:forall mode pins g hint out,
  SourceDeferredReassembly.ordinary g->SourceCheckerSplit.installHeader env(SourceCheckerSplit.header g)=ret tt->
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  CachedIndexedValues.runGroup mode fe g=ret(tt,out)->CSOK mode env out/\exists fuel,
  SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env(SourceDeferredReassembly.declaration g hint)=
    ret(mkEnv(SourceDeferredReassembly.info g hint::env_consts env)(env_tables env)).
Proof.
  intros mode pins g hint out ordinary hh old hr;unfold CachedIndexedValues.runGroup in hr;
    rewrite(CachedIndexedValues.group_reference fe env lookup)in hr.
  pose proof(CachedCheckedAcceptance.related C M H env m prefix fe lookup tables mode CoreKnot.checkFuel)as calls.
  pose proof(CachedCheckedValues.deferred_value_guards _ env g empty out old hr)as hv.
  destruct(CachedDeclarationSimulation.group mode env _ calls empty g out(empty_state mode env)
    (CachedCheckedValues.header_frame env _ hh)(CachedCheckedValues.value_frame env _ _ hv)hr)as[ho[f hf]].
  split;[exact ho|exists f;eapply SourceDeferredReassembly.run;[exact ordinary|exact hh|exact old|exact hf]].
Qed.
Theorem installed:SourceReduceInvariant.Certified env m->forall mode pins g hint out,
  verifiedChecks mode=true->SourceDeferredReassembly.ordinary g->
  SourceCheckerSplit.installHeader env(SourceCheckerSplit.header g)=ret tt->
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  CachedIndexedValues.runGroup mode fe g=ret(tt,out)->
  exists fuel,SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env(SourceDeferredReassembly.declaration g hint)=
    ret(mkEnv(SourceDeferredReassembly.info g hint::env_consts env)(env_tables env))/\
  exists model:EnvModel(mkEnv(SourceDeferredReassembly.info g hint::env_consts env)(env_tables env)),
    SourcePartialInvariant.Holds C M H _ model/\SourceReduceInvariant.Certified _ model.
Proof.
  intros cert mode pins g hint out verified ordinary hh old hr.
  destruct(source_run mode pins g hint out ordinary hh old hr)as[ho[f hf]].
  exists f;split;[exact hf|].
  apply(SourceDeclarationAcceptance.step C M H f mode pins verified env m prefix cert
    (SourceDeferredReassembly.declaration g hint)_);[|exact hf].
  unfold SourceDeferredReassembly.declaration;destruct(SourceCheckerSplit.kind g);exact I.
Qed.
End Foundation.
End CachedDeferredAcceptance.
Print Assumptions CachedDeferredAcceptance.source_run.
Print Assumptions CachedDeferredAcceptance.installed.
