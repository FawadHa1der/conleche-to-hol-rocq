(** The primitive-foundation model obtained by accepted declarations now
    supplies soundness of the actual memoized executable, not just its pure
    counterpart. The accepted family here includes every source axiom,
    ordinary value, and basis/quotient arm; general inductive blocks retain
    the explicit Supported restriction of SourceDeclarationAcceptance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceIndex SourceScopes SourceFrame SourceClaims
  SourcePartialInvariant SourceDeclarationAcceptance SourceCheckDecl SourcePrepareFront
  CachedState CachedInvariant CachedCoreCalls CachedExecutable CachedPartialScopes CachedSound.
Unset Implicit Arguments.
Module CachedFoundation.
Import BlockInstallation.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem invariant:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->
  forall phi mode fuel,verifiedChecks mode=true->
  CachedSound.Sound env m phi mode(CachedExecutable.knot mode(SourceIndex.make env)fuel).
Proof.
  intros env m hm phi mode fuel verified;apply CachedSound.knot.
  - apply SourceIndex.make_find.
  - apply SourceIndex.make_table.
  - exact(SourcePartialInvariant.scoped C M H env m hm).
  - apply CachedPartialScopes.rules;exact(SourcePartialInvariant.shape C M H env m hm).
  - apply CachedPartialScopes.rhs;exact(SourcePartialInvariant.shape C M H env m hm).
  - apply CachedPartialScopes.projections;exact(SourcePartialInvariant.tables C M H env m hm).
  - intro f;exact(SourcePartialInvariant.core C M H env m hm phi f mode verified).
Qed.
Theorem accepted:forall fuel mode pins ds env,verifiedChecks mode=true->
  Forall SourceDeclarationAcceptance.Supported ds->
  SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins ds=ret env->
  exists m:EnvModel env,forall phi mode' cachedFuel,verifiedChecks mode'=true->
    CachedSound.Sound env m phi mode'(CachedExecutable.knot mode'(SourceIndex.make env)cachedFuel).
Proof.
  intros fuel mode pins ds env verified supported hr.
  destruct(SourceDeclarationAcceptance.model C M H fuel mode pins verified ds env supported hr)as[m[hm hc]].
  exists m;intros;apply invariant;assumption.
Qed.
Theorem prepared:forall fuel mode pins pre ds env,verifiedChecks mode=true->
  Forall SourceDeclarationAcceptance.Supported pre->Forall SourceDeclarationAcceptance.Supported ds->
  SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins
    (fst(SourcePrepareFront.front pre ds)++snd(SourcePrepareFront.front pre ds))=ret env->
  exists m:EnvModel env,forall phi mode',verifiedChecks mode'=true->
    CachedSound.Sound env m phi mode'(CachedExecutable.core mode'(SourceIndex.make env)).
Proof.
  intros fuel mode pins pre ds env verified hp hd hr.
  destruct(accepted fuel mode pins _ env verified
    (SourcePrepareFront.closed_property SourceDeclarationAcceptance.Supported pre ds hp hd)hr)as[m hm].
  exists m;intros;apply hm;assumption.
Qed.
End Foundation.
End CachedFoundation.
Print Assumptions CachedFoundation.invariant.
Print Assumptions CachedFoundation.prepared.
