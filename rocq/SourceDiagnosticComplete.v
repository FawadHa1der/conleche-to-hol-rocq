(** The full concrete rich declaration checker. No core or general-block
    implementation parameter remains. Erasure preserves both failures and
    acceptance of the already connected concrete cached frontend. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreKnot SourceIndex SourcePins CachedState CachedImmediate
 CachedBlockTail CachedConcreteFrontend SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticState
 SourceDiagnosticInstall SourceDiagnosticDriver SourceDiagnosticImmediate SourceDiagnosticImmediateDriver SourceDiagnosticBlockTail.
Unset Implicit Arguments.
Module SourceDiagnosticComplete.
Module R:=SourceDiagnosticResult.
Module F:=SourceDiagnosticFailure.
Module S:=SourceDiagnosticState.
Module I:=SourceDiagnosticImmediate.
Module B:=InductiveBlocks.
Module K:=CachedImmediate.
Local Opaque CoreKnot.checkFuel.
Lemma inductive_same r(a b:K.BlockInstaller):
 (forall fe block p s,a fe block p s=b fe block p s)->
 forall fe block np s,K.inductive r a fe block np s=K.inductive r b fe block np s.
Proof.
 intros Same fe block np s;unfold K.inductive;destruct(SourcePins.basisPinHit block);[reflexivity|].
 destruct(SourcePins.indParamsOk np block)eqn:Params;cbn[BlockInstallation.guard CachedState.bindC CachedDeclarationChecks.CachedDeclarationChecks.lift BlockInstallation.bind BlockInstallation.ret fst snd];[|reflexivity].
 destruct(B.blockParts np block);[apply Same|reflexivity].
Qed.
Lemma immediate_same mode fuel pins(a b:K.BlockInstaller):
 (forall fe block p s,a fe block p s=b fe block p s)->
 forall fe d s,K.check mode fuel pins a fe d s=K.check mode fuel pins b fe d s.
Proof.
 intros Same fe d s;destruct d;cbn[K.check];try reflexivity;apply inductive_same;exact Same.
Qed.
Definition check mode fuel pins:=I.check mode fuel pins(SourceDiagnosticBlockTail.checkBlock mode fuel).
Definition step mode fuel pins fe d:=S.bind S.flush(fun _=>check mode fuel pins fe d).
Definition declarations mode pins:=SourceDiagnosticDriver.checkDecls mode(step mode CoreKnot.checkFuel pins).
Theorem check_refines mode fuel pins fe d:
 S.Refines(check mode fuel pins fe d)(K.check mode fuel pins(CachedBlockTail.checkBlock mode fuel)fe d).
Proof.
 intro s;unfold check;rewrite I.check_refines;apply immediate_same.
 intros view block p state;apply SourceDiagnosticBlockTail.refines.
Qed.
Theorem step_refines mode fuel pins fe d:
 S.Refines(step mode fuel pins fe d)(K.step mode fuel pins(CachedBlockTail.checkBlock mode fuel)fe d).
Proof.
 unfold step,K.step;apply S.bind_refines;[apply S.flush_refines|intro;apply check_refines].
Qed.
Theorem erasure mode pins ds:F.eraseResult(declarations mode pins ds)=CachedConcreteFrontend.declarations mode pins ds.
Proof.
 unfold declarations;rewrite SourceDiagnosticDriver.check_erasure.
 unfold CachedConcreteFrontend.declarations,K.declarations,CachedConcreteFrontend.installer.
 apply SourceDiagnosticImmediateDriver.declarations_same;intros fe d s;apply step_refines.
Qed.
Theorem acceptance mode pins ds env:declarations mode pins ds=inr env<->CachedConcreteFrontend.declarations mode pins ds=inr env.
Proof.
 rewrite <-erasure;unfold F.eraseResult;destruct(declarations mode pins ds);split;intro Equal;try discriminate;inversion Equal;reflexivity.
Qed.
End SourceDiagnosticComplete.
Print Assumptions SourceDiagnosticComplete.erasure.
Print Assumptions SourceDiagnosticComplete.acceptance.
