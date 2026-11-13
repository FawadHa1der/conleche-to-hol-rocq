(** The proved presized arena storage instantiates the empty physical name
    graph. Empty record and pooled-string observations are discharged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaInitialStorage AguaLArenaNameGraph AguaLArenaNamePhysical.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
  AguaLArenaInitialStorage AguaLArenaNameGraph AguaLArenaNamePhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameInitial.
Local Opaque U W.
Theorem empty_stores_name_observed m : EmptyConstructorStores m -> NameObserved emptyNameGraph m.
Proof.
  intro Stores.
  assert (Counts:forall c,U (count (constructorSchema c) m (W 0))=0 /\ U (count (constructorSchema c) m (W 1))=0).
  { intro c; pose proof (Stores c unit word (fun _ _=>true) (fun _ _ _ _=>True)
      (fun _ _ _=>W 0) (fun _ _ _ _=>True)) as [_ [_ [P [S _]]]].
    exact (conj (proj1 P) (proj1 S)). }
  pose proof (Stores CAnon unit word (fun _ _=>true) (fun _ _ _ _=>True)
    (fun _ _ _=>W 0) (fun _ _ _ _=>True)) as [_ [Flag _]].
  split; [exact Flag|].
  split; constructor; cbn [emptyNameGraph emptyNameTables persistentNames scratchNames anonRows strRows numRows empty nodes].
  - exact (proj1 (Counts CAnon)).
  - exact (proj1 (Counts CStr)).
  - exact (proj1 (Counts CNum)).
  - intros i key H; rewrite nth_error_nil in H; discriminate.
  - intros i key H; rewrite nth_error_nil in H; discriminate.
  - exact (proj2 (Counts CAnon)).
  - exact (proj2 (Counts CStr)).
  - exact (proj2 (Counts CNum)).
  - intros i key H; rewrite nth_error_nil in H; discriminate.
  - intros i key H; rewrite nth_error_nil in H; discriminate.
Qed.
Theorem initial_name_observed m : EmptyArenaStorage m -> NameObserved emptyNameGraph m.
Proof. intros [_ [Stores _]]; now apply empty_stores_name_observed. Qed.
Print Assumptions initial_name_observed.
End AguaLArenaNameInitial.
