(** A finite derivation measures the current round separately from
    later rounds, including all the rounds of each recursive major. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record budget := bill { here:nat; later:nat; turns:nat }.
Definition need b := Nat.max (here b) (later b).
Definition last d := bill d 0 1.
Definition resume d b := bill d (need b) (S (turns b)).
Definition beta b := bill (S (here b)) (later b) (turns b).
Definition fork a b := bill (Nat.max (S (need a)) (S (S (here b)))) (later b) (turns b).
Definition limit := whnf_round_limit NormalReduction.

Section Routes.
Variable (ds:environment) (ps:list name) (g:Syntax.context).

Inductive plan : expr -> expr -> budget -> Prop :=
| stop e d :
    profile ds ps g e e d -> core_reduce_native e = Accept None ->
    core_unfold ds ps e = Accept None -> plan e e (last d)
| delta e d z y b :
    profile ds ps g e e d -> core_reduce_native e = Accept None ->
    core_unfold ds ps e = Accept (Some z) -> plan z y b -> plan e y (resume d b)
| batch n bi A body x xs y b :
    plan (core_beta (ELam n bi A body) (x::xs)) y b ->
    plan (core_apps (ELam n bi A body) (x::xs)) y (beta b)
| node u M m i t P xs y a b :
    check_levels ps [u] = Accept tt ->
    plan t (major P) a -> turns a <= limit ->
    plan (core_apps (EApp m P) xs) y b ->
    plan (core_apps (redex u M m i t) xs) y (fork a b).

Definition completes e y b :=
  exists h, profile ds ps g e h (here b) /\
  forall r k input, core (S k) ds ps g input = Accept h ->
  whnf_loop (S r) (checker k ds ps) k ds ps g input =
    if (turns b <=? S r) && (later b <=? k) then Accept y else Decline OutOfFuel.

Lemma positive e y b : plan e y b -> 0 < turns b.
Proof. induction 1; cbn [last resume fork beta turns] in *; lia. Qed.

Lemma loop e y b : 0 < turns b -> completes e y b ->
  forall r k, whnf_loop r (checker k ds ps) k ds ps g e =
   if (turns b <=? r) && (need b <=? k) then Accept y else Decline OutOfFuel.
Proof.
  intros pos [h [work done]] [|r] k.
  - destruct (Nat.leb_spec (turns b) 0);[lia|reflexivity].
  - specialize (work k). unfold timed in work. unfold need.
    destruct (Nat.leb_spec (here b) k).
    + rewrite (done r k _ work).
      destruct (Nat.leb_spec (later b) k),(Nat.leb_spec (Nat.max (here b) (later b)) k);
        try lia;reflexivity.
    + destruct (Nat.leb_spec (Nat.max (here b) (later b)) k);[lia|].
      rewrite andb_false_r. unfold whnf_loop. apply run_whnf_rounds_decline.
      unfold whnf_round_step. rewrite expand_core in work. now rewrite work.
Qed.

Lemma outer h k input :
  core_nat_ready ds = false -> core_reduce_native h = Accept None ->
  core (S k) ds ps g input = Accept h ->
  whnf_round_step (checker k ds ps) k ds ps g input = finish_whnf_unfold ds ps h.
Proof.
  intros no native run. unfold whnf_round_step. rewrite expand_core in run.
  rewrite run. cbn [bind].
  assert (na : core_reduce_nat (checker k ds ps) k ds g h = Accept None)
    by (rewrite core_reduce_nat_dispatch_equivalent; unfold core_reduce_nat_reference;
        now rewrite no).
  destruct h; try (rewrite native; cbn [bind]; now rewrite na).
  now rewrite no,andb_false_r.
Qed.

Lemma calculated e y b :
  core_nat_ready ds = false -> entries ds Direct -> plan e y b -> completes e y b.
Proof.
  intros no hit route.
  induction route as [e d init hook finish|e d z y b init hook next path ih|
    n bi A body x xs y b path [h [work done]]|
    u M m i t P xs y a b checked maj ih cap path [h [work done]]].
  - exists e. split;[assumption|]. intros r k input run. unfold whnf_loop.
    cbn [run_whnf_rounds]. rewrite (outer no hook run).
    unfold finish_whnf_unfold. now rewrite finish.
  - exists e. split;[assumption|]. intros r k input run. unfold whnf_loop.
    cbn [run_whnf_rounds]. rewrite (outer no hook run).
    unfold finish_whnf_unfold. rewrite next. exact (loop (positive path) ih r k).
  - exists h. split;[|exact done]. intros [|k]; rewrite apply_batch;[reflexivity|exact (work k)].
  - exists h. split;[|exact done].
    apply (@through ds ps g hit u checked M m i t xs P h (need a) (here b));[|assumption].
    intro k. pose proof (loop (positive maj) ih limit k) as f.
    rewrite (proj2 (Nat.leb_le _ _) cap) in f. exact f.
Qed.

Theorem exact_cost e y b :
  core_nat_ready ds = false -> entries ds Direct -> plan e y b ->
  forall r k, whnf_loop r (checker k ds ps) k ds ps g e =
   if (turns b <=? r) && (need b <=? k) then Accept y else Decline OutOfFuel.
Proof. intros no hit p. exact (loop (positive p) (calculated no hit p)). Qed.

Theorem public d X e y b :
  chunks ds -> entries ds Direct -> plan e y b -> read ps d e = Some X ->
  forall f, whnf f ds ps g e =
   if (turns b <=? limit) && (S (need b) <=? f) then Accept y else Decline OutOfFuel.
Proof.
  intros formed hit path rd [|k].
  - rewrite (eq_refl : (S (need b) <=? 0) = false),andb_false_r. reflexivity.
  - unfold whnf. rewrite (read_supported rd ds).
    exact (exact_cost (no_nat formed) hit path limit k).
Qed.
End Routes.

Print Assumptions positive.
Print Assumptions loop.
Print Assumptions outer.
Print Assumptions calculated.
Print Assumptions exact_cost.
Print Assumptions public.
