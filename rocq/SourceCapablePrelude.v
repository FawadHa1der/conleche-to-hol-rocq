(** The exact pinned prelude constructs the enriched stored foundation,
    including all former syntax and constructor readings, from empty. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  HoleAcc SourceCapableFoundation SourceCapableFlatFold SourcePreludeParse SourcePreludeState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCapablePrelude.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model:exists model:EnvModel SourcePreludeState.environment,
  inhabited(SourceCapableFoundation.State C M H SourcePreludeState.environment model).
Proof.
  exact(SourceCapableFlatFold.empty_start C M H SourcePreludeState.fuel ModeVerified[]eq_refl
    OccChoice TupleExt TreeMeta SourcePreludeParse.declarations SourcePreludeState.environment
    SourcePreludeState.flat_scope SourcePreludeState.accepted).
Qed.
End Foundation.
End SourceCapablePrelude.
Print Assumptions SourceCapablePrelude.model.
