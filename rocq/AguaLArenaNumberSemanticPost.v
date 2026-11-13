(** Semantic numeric-name results retain the same full physical numeric-name
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameNumberRelation AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend
  AguaLArenaNumberFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameNumberRelation
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend 
  AguaLArenaNumberFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberSemanticPost.
Definition NumberPost before parent num value m := exists graph,
  NameViewsExtend before graph /\ NameObserved graph m /\
  NameNumberStore m (nameScratchOpen graph) (numRows (persistentNames graph)) (numRows (scratchNames graph)) /\
  NameDenotes graph value (NameNum parent (Z.to_nat (U num))).
Theorem number_observed_store_mode graph m on : NameObserved graph m ->
  NameNumberStore m on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  NameNumberStore m (nameScratchOpen graph) (numRows (persistentNames graph)) (numRows (scratchNames graph)).
Proof.
  intros Obs Store; pose proof Store as [_ [Flag _]].
  assert (Mode:nameScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem number_post_hit graph parent num value m on :
  NameObserved graph m ->
  NameNumberStore m on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  NameDenotes graph value (NameNum parent (Z.to_nat (U num))) -> NumberPost graph parent num value m.
Proof.
  intros Obs Store Value; exists graph; split; [intros h n View; exact View|];
    split; [exact Obs|]; split; [|exact Value].
  exact (number_observed_store_mode graph m on Obs Store).
Qed.
Theorem number_post_append graph m parent pre num value mf scratch on dd :
  NameObserved (numberAfter graph m scratch pre num dd) mf ->
  NameNumberStore mf on (numRows (persistentNames (numberAfter graph m scratch pre num dd)))
      (numRows (scratchNames (numberAfter graph m scratch pre num dd))) ->
  NameDenotes (numberAfter graph m scratch pre num dd) value (NameNum parent (Z.to_nat (U num))) ->
  NumberPost graph parent num value mf.
Proof.
  intros Obs Store Value; exists (numberAfter graph m scratch pre num dd); split.
  - apply name_graph_views_extend; apply append_name_graph_extend.
  - split; [exact Obs|]; split; [|exact Value].
    exact (number_observed_store_mode (numberAfter graph m scratch pre num dd) mf on Obs Store).
Qed.
Print Assumptions number_post_append.
End AguaLArenaNumberSemanticPost.
