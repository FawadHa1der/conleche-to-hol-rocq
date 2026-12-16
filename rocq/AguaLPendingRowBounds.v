(** Discharge Fits from physical source rows at the preparation boundary.
    The readback after installation is an equality to the exact group built
    from DECL and DLP, with no persistent-handle premise on the caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLEnvInstallValue
  AguaLEnvPromoteVg AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingSuffix AguaLPendingPromotionBounds
  AguaLPendingRowPersistent.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLEnvInstallValue
  AguaLEnvPromoteVg AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingSuffix AguaLPendingPromotionBounds
  AguaLPendingRowPersistent.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRowBounds.

Local Opaque W U decVG preparedDecls.

Definition Readback prepared i mid g vk c x ws :=
  Fits c x ws /\ installed prepared i vk c x ws = installedGroup prepared (W (Z.of_nat i)) vk /\
  decVG (erecP mid) (Z.to_nat (U g)) = Some (installedGroup prepared (W (Z.of_nat i)) vk).

Theorem arena levels prepared declarations i v mid g vk c x ws :
  Closed prepared ->
  FullDeclarationArena levels prepared declarations ->
  i < List.length declarations ->
  Raised prepared i v mid g vk c x ws ->
  Readback prepared i mid g vk c x ws.
Proof.
  intros Flag Rows Inside RaisedAt.
  apply (raised_direct _ _ _ _ _ _ _ _ _ RaisedAt).
  destruct RaisedAt as (ci & code & fuel & src & next & before & pointers & promoted &
    pushed & Tag & _).
  exact (persistent_at _ _ _ _ _ _ _ Flag Rows Inside Tag).
Qed.

Theorem source user levels prepared raw i v mid g vk c x ws :
  Closed prepared ->
  SourceRows user levels prepared raw ->
  i < List.length (preparedDecls user) ->
  Raised prepared i v mid g vk c x ws ->
  exists d, nth_error (preparedDecls user) i = Some d /\
    Row levels prepared raw i d /\ Readback prepared i mid g vk c x ws.
Proof.
  intros Flag [_ [Rows _]] Inside RaisedAt.
  apply nth_error_Some in Inside.
  destruct (nth_error (preparedDecls user) i) as [d|] eqn:At; [|contradiction].
  pose proof (proj1 (Rows _ _) At) as RowAt.
  exists d. split; [first [reflexivity | exact At]|]. split; [exact RowAt|].
  apply (raised_direct _ _ _ _ _ _ _ _ _ RaisedAt).
  destruct RaisedAt as (ci & code & fuel & src & next & before & pointers & promoted &
    pushed & Tag & _).
  destruct RowAt as (orig & _ & _ & Live).
  exact (persistent_row _ _ _ _ _ _ _ Flag Live Tag).
Qed.

End AguaLPendingRowBounds.
Print Assumptions AguaLPendingRowBounds.source.
