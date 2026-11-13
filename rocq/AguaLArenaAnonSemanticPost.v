(** Semantic anonymous-name results retain the same full physical nullary
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNullaryAppend AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend
  AguaLArenaAnonCallObservation AguaLArenaAnonFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend 
  AguaLArenaAnonCallObservation AguaLArenaAnonFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonSemanticPost.
Definition AnonPost before value m := exists graph,
  NameViewsExtend before graph /\ NameObserved graph m /\
  NullaryStore unit word NameKind (constructorSchema CAnon) m (nameScratchOpen graph) (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) /\
  NameDenotes graph value NameAnon.
Theorem anon_observed_store_mode graph m on : NameObserved graph m ->
  NullaryStore unit word NameKind (constructorSchema CAnon) m on (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) m (nameScratchOpen graph) (anonRows (persistentNames graph)) (anonRows (scratchNames graph)).
Proof.
  intros Obs Store; pose proof Store as [_ [Flag _]].
  assert (Mode:nameScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem anon_post_hit graph value m on :
  NameObserved graph m ->
  NullaryStore unit word NameKind (constructorSchema CAnon) m on (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->
  NameDenotes graph value NameAnon -> AnonPost graph value m.
Proof.
  intros Obs Store Value; exists graph; split; [intros h n View; exact View|];
    split; [exact Obs|]; split; [|exact Value].
  exact (anon_observed_store_mode graph m on Obs Store).
Qed.
Theorem anon_post_append graph value mf scratch on dd :
  NameObserved (anonAfter graph scratch dd) mf ->
  NullaryStore unit word NameKind (constructorSchema CAnon) mf on (anonRows (persistentNames (anonAfter graph scratch dd)))
      (anonRows (scratchNames (anonAfter graph scratch dd))) ->
  NameDenotes (anonAfter graph scratch dd) value NameAnon ->
  AnonPost graph value mf.
Proof.
  intros Obs Store Value; exists (anonAfter graph scratch dd); split.
  - apply name_graph_views_extend; apply append_name_graph_extend.
  - split; [exact Obs|]; split; [|exact Value].
    exact (anon_observed_store_mode (anonAfter graph scratch dd) mf on Obs Store).
Qed.
Print Assumptions anon_post_append.
End AguaLArenaAnonSemanticPost.
