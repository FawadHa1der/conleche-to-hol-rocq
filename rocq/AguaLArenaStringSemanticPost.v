(** Semantic string-name results retain the same full physical string-name
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameStringRelation AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend
  AguaLArenaStringFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameStringRelation
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend 
  AguaLArenaStringFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringSemanticPost.
Definition StringPost before parent component value m := exists graph,
  NameViewsExtend before graph /\ NameObserved graph m /\
  NameStringStore m (nameScratchOpen graph) (strRows (persistentNames graph)) (strRows (scratchNames graph)) /\
  NameDenotes graph value (NameStr parent component).
Theorem string_observed_store_mode graph m on : NameObserved graph m ->
  NameStringStore m on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  NameStringStore m (nameScratchOpen graph) (strRows (persistentNames graph)) (strRows (scratchNames graph)).
Proof.
  intros Obs Store; pose proof Store as [_ [Flag _]].
  assert (Mode:nameScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem string_post_hit graph parent component value m on :
  NameObserved graph m ->
  NameStringStore m on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  NameDenotes graph value (NameStr parent component) -> StringPost graph parent component value m.
Proof.
  intros Obs Store Value; exists graph; split; [intros h n View; exact View|];
    split; [exact Obs|]; split; [|exact Value].
  exact (string_observed_store_mode graph m on Obs Store).
Qed.
Theorem string_post_append graph m parent pre component value mf scratch on dd :
  NameObserved (stringAfter graph m scratch pre component dd) mf ->
  NameStringStore mf on (strRows (persistentNames (stringAfter graph m scratch pre component dd)))
      (strRows (scratchNames (stringAfter graph m scratch pre component dd))) ->
  NameDenotes (stringAfter graph m scratch pre component dd) value (NameStr parent component) ->
  StringPost graph parent component value mf.
Proof.
  intros Obs Store Value; exists (stringAfter graph m scratch pre component dd); split.
  - apply name_graph_views_extend; apply append_name_graph_extend.
  - split; [exact Obs|]; split; [|exact Value].
    exact (string_observed_store_mode (stringAfter graph m scratch pre component dd) mf on Obs Store).
Qed.
Print Assumptions string_post_append.
End AguaLArenaStringSemanticPost.
