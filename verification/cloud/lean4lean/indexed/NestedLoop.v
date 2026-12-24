(** Reflect successful rounds given reflection of their cores. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck FamilyStream.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Reflect.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E) (hit:entries ds Direct).

Lemma beta_eq n bi A body x xs :
  @preserves E ps d (core_apps (ELam n bi A body) (x::xs))
                    (core_beta (ELam n bi A body) (x::xs)).
Proof.
  destruct (ArrowReader.batch n bi A body x xs) as [z [step rest]].
  exact (raw_equal state (VRTC_head step rest)).
Qed.

Theorem typed e y b : plan ds ps g e y b -> @preserves E ps d e y.
Proof.
  induction 1 as [e j _ _ _|e j z y b _ _ op _ ih|
    n bi A body x xs y b _ ih|u M m i t P xs y a b ok _ p _ _ q].
  - exact (raw_equal state VRTC_rfl).
  - exact (compose (jump_equal formed state (unfolded_jump op)) ih).
  - exact (compose (@beta_eq n bi A body x xs) ih).
  - exact (compose (@FamilyStream.tail ds tr E ps formed state hit d u M m i t P xs p) q).
Qed.

Record prefix e h : Prop := {
  value : settled h;
  valid : checked ds ps h;
  fixed : exists j, profile ds ps g h h j;
  sound : @preserves E ps d e h;
  plug : forall y b, plan ds ps g h y b -> exists a, plan ds ps g e y a
}.

Lemma identity e j : settled e -> checked ds ps e -> profile ds ps g e e j -> prefix e e.
Proof.
  intros a b c. constructor;eauto.
  intros X r. exists X. auto.
Qed.

Definition reflect k :=
  forall e X h, read ps d e = Some X ->
    core (S k) ds ps g e = Accept h -> prefix e h.

Lemma loop k : reflect k -> forall r e X y, read ps d e = Some X ->
  whnf_loop r (checker k ds ps) k ds ps g e = Accept y ->
  settled y /\ checked ds ps y /\ exists b, plan ds ps g e y b.
Proof.
  intro inner. induction r as [|r ih];intros e X y rd run; [discriminate|].
  unfold whnf_loop in run. cbn [run_whnf_rounds] in run.
  destruct (whnf_round_step _ _ _ _ _ _) as [reply| |] eqn:act;try discriminate.
  destruct (round_cases (no_nat formed) act) as (h & c & hook & last).
  destruct (inner e X h rd c) as [nf good [j cost] step extend].
  destruct reply as [z|z].
  - injection run as ->. destruct last as [-> finish].
    split;[assumption|]. split;[assumption|]. exact (extend _ _ (stop cost hook finish)).
  - assert (unfolds : core_unfold ds ps h = Accept (Some z)).
    { rewrite (outer (no_nat formed) hook c) in act.
      unfold finish_whnf_unfold in act. destruct (core_unfold _ _ _) as [[a|]| |];try discriminate.
      now injection act as ->. }
    destruct (compose step (jump_equal formed state last) rd) as [Z [rz _]].
    destruct (ih z Z y rz run) as (nf' & good' & b & path).
    split;[assumption|]. split;[assumption|]. exact (extend _ _ (delta cost hook unfolds path)).
Qed.
End Reflect.

Print Assumptions beta_eq.
Print Assumptions typed.
Print Assumptions identity.
Print Assumptions loop.
