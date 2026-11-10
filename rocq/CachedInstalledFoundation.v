(** The general installed semantic invariant supplies the actual memoized
    checker at every fuel. Nonempty projection tables and arbitrary
    previously constructed families are included in the cached knot. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreKnot SourceIndex CachedExecutable CachedSound SourceInstalledInvariant.
Unset Implicit Arguments.
Module CachedInstalledFoundation.
Import BlockInstallation.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem invariant:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  forall phi mode fuel,verifiedChecks mode=true->
  CachedSound.Sound env model phi mode(CachedExecutable.knot mode(SourceIndex.make env)fuel).
Proof.
  intros env model old phi mode fuel verified;apply CachedSound.knot.
  - apply SourceIndex.make_find.
  - apply SourceIndex.make_table.
  - exact(SourceInstalledInvariant.scoped C M H env model old).
  - exact(SourceInstalledInvariant.rules C M H env model old).
  - exact(SourceInstalledInvariant.rhs C M H env model old).
  - exact(SourceInstalledInvariant.projection_scope C M H env model old).
  - intro f;exact(SourceInstalledInvariant.core C M H env model old phi f mode verified).
Qed.
End Foundation.
End CachedInstalledFoundation.
Print Assumptions CachedInstalledFoundation.invariant.
