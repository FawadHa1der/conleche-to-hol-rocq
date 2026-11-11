(** The exact parsed prelude has a full stored foundation constructed from
    the empty environment, including its actual And and Bool blocks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  HoleAcc SourceStoredFoundation SourceStoredFlatFold SourcePreludeParse SourcePreludeState.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreludeFoundation.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model:exists model:EnvModel SourcePreludeState.environment,
  inhabited(SourceStoredFoundation.State C M H SourcePreludeState.environment model).
Proof.
  exact(SourceStoredFlatFold.empty_start C M H SourcePreludeState.fuel ModeVerified[]eq_refl
    OccChoice TupleExt TreeMeta SourcePreludeParse.declarations SourcePreludeState.environment
    SourcePreludeState.flat_scope SourcePreludeState.accepted).
Qed.
End Foundation.
End SourcePreludeFoundation.
Print Assumptions SourcePreludeFoundation.model.
