(** Memory representation is independent of control-flow metadata. Only
    the proved source fact map changes at joins, sequence and loop heads. *)
From ConLeche Require Import AguaL AguaLBce AguaLCompileContext AguaLStateContext AguaLFlowState AguaLCompilerState
  AguaLStableBases AguaLWriteSeparation AguaLMemoryState.
Import AguaLBce AguaLCompileContext AguaLStateContext AguaLFlowState AguaLCompilerState AguaLStableBases AguaLWriteSeparation AguaLMemoryState.
Set Implicit Arguments.
Module AguaLMemoryContext.
Lemma stable_bases_refl d : StableBases d d.
Proof. constructor; reflexivity. Qed.
Lemma stable_bases_trans d u v : StableBases d u -> StableBases u v -> StableBases d v.
Proof. intros A B; constructor; [rewrite (stable_stack B),(stable_stack A)|rewrite (stable_table B),(stable_table A)]; reflexivity. Qed.
Theorem physical_write_separation c c' t w l d : SamePhysicalContext c c' -> WriteSeparation c t w l d -> WriteSeparation c' t w l d.
Proof.
  destruct c,c'; unfold SamePhysicalContext; cbn [tab localsCount allocation tierVariable].
  intros [Table [Locals [Alloc Tier]]]; subst; intro Safe; constructor.
  - intros a Dom j Bound; destruct (separated_bytes Safe a Dom j Bound) as [Own [Rest Local]];
      split; [exact Own|split; [destruct Rest; constructor; assumption|exact Local]].
  - intros a Dom j Bound; destruct (separated_words Safe a Dom j Bound) as [Own [Rest Local]];
      split; [exact Own|split; [destruct Rest; constructor; assumption|exact Local]].
  - intros a value Dom j Bound; destruct (separated_tiers Safe a value Dom j Bound) as [Own [Rest Local]];
      split; [exact Own|split; [destruct Rest; constructor; assumption|exact Local]].
  - intros a value Dom j Bound; destruct (separated_packed Safe a value Dom j Bound) as [Own [Rest Local]];
      split; [exact Own|split; [destruct Rest; constructor; assumption|exact Local]].
  - intros g G; destruct (separated_globals Safe G) as [Rest Local]; split; [destruct Rest; constructor; assumption|exact Local].
Qed.
Theorem memory_recontext c c' t w l d budget : SamePhysicalContext c c' -> MemoryState c t w l d budget ->
  FlowState c' l -> MemoryState c' t w l d budget.
Proof.
  intros Same State Flow; constructor.
  - constructor; [eapply physical_context_state; [exact Same|exact (compiler_stack (memory_compiler State))]|
      exact (compiler_relative (memory_compiler State))|exact Flow].
  - exact (memory_domain State).
  - eapply physical_write_separation; [exact Same|exact (memory_separate State)].
  - exact (memory_layout State).
Qed.
Theorem memory_head c t w l d budget body : MemoryState c t w l d budget ->
  MemoryState (withFacts c (headF (boundsFacts c) body)) t w l d budget.
Proof.
  intro State; eapply memory_recontext with (c:=c); [repeat split; reflexivity|exact State|apply flow_head; exact (compiler_flow (memory_compiler State))].
Qed.
Lemma withFacts_twice c fa ga : withFacts (withFacts c fa) ga=withFacts c ga.
Proof. reflexivity. Qed.
Lemma postF_none s : postF None s=None.
Proof. destruct s; reflexivity. Qed.
Lemma postF_sequence fa s t : postF fa (AguaL.Seq s t)=postF (postF fa s) t.
Proof. destruct fa; [reflexivity|rewrite !postF_none; reflexivity]. Qed.
Print Assumptions memory_recontext.
End AguaLMemoryContext.
