(** Every expression or short-circuit condition access recorded by the
    upstream analysis has passed its source bounds check after evaluation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompilerLoad AguaLBce AguaLBceFacts AguaLBceConnect AguaLBceOperations.
Import ListNotations X64Words AguaLCompilerLoad AguaLBce AguaLBceFacts AguaLBceConnect AguaLBceOperations.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceLoads.
Lemma bind_ok A B (r : AguaL.result A) (f : A -> AguaL.result B) v :
  AguaL.bind r f=AguaL.Ok v -> exists x,r=AguaL.Ok x /\ f x=AguaL.Ok v.
Proof. destruct r; cbn [AguaL.bind]; [intro H; eauto|discriminate]. Qed.
Arguments bind_ok {A B r f v} _.
Lemma ld8_bound m a i v : AguaL.ld8 m a i=AguaL.Ok v -> U i<Z.of_nat (List.length (AguaL.bytes m a)).
Proof.
  unfold AguaL.ld8,AguaL.mapResult,AguaL.checked; destruct (AguaL.getZ _ _) eqn:E; [|discriminate].
  intro H; exact (proj2 (@getZ_bound byte _ _ _ E)).
Qed.
Lemma ld64_bound m a i v : AguaL.ld64 m a i=AguaL.Ok v -> U i<Z.of_nat (List.length (AguaL.words m a)).
Proof.
  unfold AguaL.ld64,AguaL.checked; destruct (AguaL.getZ _ _) eqn:E; [|discriminate].
  intro H; exact (proj2 (@getZ_bound word _ _ _ E)).
Qed.
Lemma ld32_bound m a i v : AguaL.ld32 m a i=AguaL.Ok v -> U i<2*Z.of_nat (List.length (AguaL.words m a)).
Proof.
  unfold AguaL.ld32,AguaL.checked; destruct (AguaL.getZ _ _) eqn:E; [|discriminate].
  intro H; pose proof (proj2 (@getZ_bound word _ _ _ E)).
  pose proof (Z.div_mod (U i) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U i) 2 ltac:(lia)); lia.
Qed.
Theorem loads_sound l e v : AguaL.evalE e l=AguaL.Ok v -> LoadsOk l (loads e).
Proof.
  revert v; induction e; intros value E; cbn [AguaL.evalE] in E; cbn [loads]; try apply loads_nil.
  - destruct (bind_ok E) as [va [EA ERest]]; destruct (bind_ok ERest) as [vb [EB _]].
    apply loads_append; [eapply IHe1,EA|eapply IHe2,EB].
  - destruct (bind_ok E) as [j [J Read]]; eapply loads_cons; [exact J|eapply ld8_bound,Read|reflexivity|eapply IHe,J].
  - destruct (bind_ok E) as [j [J Read]]; eapply loads_cons; [exact J|eapply ld64_bound,Read|reflexivity|eapply IHe,J].
  - destruct (bind_ok E) as [va [EA ERest]]; destruct (bind_ok ERest) as [vb [EB _]].
    apply loads_append; [eapply IHe1,EA|eapply IHe2,EB].
  - destruct (bind_ok E) as [j [J _]]; eapply IHe,J.
  - destruct (bind_ok E) as [u [T E']]; destruct (bind_ok E') as [j [J Read]].
    apply loads_append; [|apply loads_append; [eapply IHe1,T|eapply IHe2,J]].
    eapply loads_opt; [exact J|eapply ld64_bound,Read|intros key K; eapply keyT_length; eauto].
  - destruct (bind_ok E) as [u [T _]]; eapply IHe,T.
  - destruct (bind_ok E) as [j [J _]]; eapply IHe,J.
  - destruct (bind_ok E) as [u [T E']]; destruct (bind_ok E') as [j [J Read]].
    apply loads_append; [|apply loads_append; [eapply IHe1,T|eapply IHe2,J]].
    eapply loads_opt; [exact J|eapply ld32_bound,Read|intros key K; eapply key32_length; eauto].
  - destruct (bind_ok E) as [u [T E']]; destruct (bind_ok E') as [j [J E'']].
    destruct (bind_ok E'') as [v [Read _]].
    apply loads_append; [|apply loads_append; [eapply IHe1,T|eapply IHe2,J]].
    eapply loads_opt; [exact J|eapply ld64_bound,Read|intros key K; eapply keyT_length; eauto].
Qed.
Theorem loadsAny_sound l c b : AguaL.evalC c l=AguaL.Ok b -> LoadsOk l (loadsAny c).
Proof.
  revert b; induction c; intros value E; cbn [AguaL.evalC] in E; cbn [loadsAny].
  - destruct (bind_ok E) as [va [EA ERest]]; destruct (bind_ok ERest) as [vb [EB _]].
    apply loads_append; [eapply loads_sound,EA|eapply loads_sound,EB].
  - destruct (bind_ok E) as [a [A _]]; eapply IHc1,A.
  - destruct (bind_ok E) as [a [A _]]; eapply IHc1,A.
  - destruct (bind_ok E) as [a [A _]]; eapply IHc,A.
Qed.
Theorem condLoads_sound l c pol : AguaL.evalC c l=AguaL.Ok pol -> LoadsOk l (loadsC c pol).
Proof.
  revert pol; induction c; intros pol E; cbn [AguaL.evalC] in E; cbn [loadsC].
  - destruct (bind_ok E) as [va [EA ERest]]; destruct (bind_ok ERest) as [vb [EB _]].
    apply loads_append; [eapply loads_sound,EA|eapply loads_sound,EB].
  - destruct (bind_ok E) as [a [A B]]; destruct pol.
    + destruct a; [apply loads_append; [eapply IHc1,A|eapply IHc2,B]|discriminate].
    + eapply loadsAny_sound,A.
  - destruct (bind_ok E) as [a [A B]]; destruct pol.
    + eapply loadsAny_sound,A.
    + destruct a; [discriminate|apply loads_append; [eapply IHc1,A|eapply IHc2,B]].
  - destruct (bind_ok E) as [a [A B]]; inversion B; subst pol; rewrite Bool.negb_involutive; eapply IHc,A.
Qed.
Theorem argsLoads_sound l es vs : AguaL.evalArgs es l=AguaL.Ok vs -> LoadsOk l (flat_map loads es).
Proof.
  revert vs; induction es; intros vs E; cbn [AguaL.evalArgs flat_map] in *; [apply loads_nil|].
  destruct (bind_ok E) as [v [V E']]; destruct (bind_ok E') as [rest [Rest _]].
  apply loads_append; [eapply loads_sound,V|eapply IHes,Rest].
Qed.
Print Assumptions condLoads_sound.
End AguaLBceLoads.
