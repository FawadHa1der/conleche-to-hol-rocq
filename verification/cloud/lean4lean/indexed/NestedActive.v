(** Invert a successful saturated call without a supplied trace,
    index comparison, gate on the major or typing for the output. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck FamilyStream NestedLoop.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma read_prefix ps d xs : forall e X, read ps d (core_apps e xs) = Some X ->
  exists Y, read ps d e = Some Y.
Proof.
  induction xs as [|x xs ih];intros e X rd;[eauto|].
  destruct (ih (EApp e x) X rd) as [z r]. cbn [read] in r.
  destruct (read ps d e);[eauto|discriminate].
Qed.

Section Active.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E) (hit:entries ds Direct)
  (plain:core_structure ds owner = false).
Context {u:level} (ok:check_levels ps [u] = Accept tt).
Variables (M m i t:expr) (xs:list expr).
Let e := core_apps (redex u M m i t) xs.

Lemma stuck z Y b :
  plan ds ps g t z b -> turns b <= limit -> read ps d z = Some Y ->
  field_at z = None -> profile ds ps g e e (S (need b)).
Proof.
  intros path cap rd miss [|k];[exact (@low ds ps g u M m i t xs)|].
  unfold e. rewrite (dispatch_step hit ok).
  pose proof (exact_cost (no_nat formed) hit path limit k) as a.
  rewrite (proj2 (Nat.leb_le _ _) cap) in a.
  change (whnf_method (checker (S k) ds ps) g t = timed (need b) k z) in a.
  unfold timed in a |- *. cbn [Nat.leb]. destruct (need b <=? k).
  - now rewrite (@no_rule ds ps g hit plain u M m i t xs _ _ z d Y a rd miss).
  - now rewrite (@short_major ds g hit u M m i t xs _ _ a).
Qed.

Lemma residual k P :
  whnf_method (checker (S k) ds ps) g t = Accept (major P) ->
  core (S (S k)) ds ps g e =
    core k ds ps g (core_apps (EApp m P) xs).
Proof.
  intro r. unfold e. rewrite (dispatch_step hit ok).
  pose proof (@dispatch ds Direct _ (S k) g [u] M m i t xs _ [] [P] hit r eq_refl) as run.
  change (core_reduce_recursor (checker (S k) ds ps) (S k) ds g e =
    Accept (Some (core_apps (rhs Direct [u]) (M::m::P::xs)))) in run.
  unfold e in run. rewrite run. cbn [bind]. destruct k as [|k].
  - change (core 1 ds ps g (core_apps (EApp (rhs Direct [u]) M) (m::P::xs)) = Decline OutOfFuel).
    destruct (app_shape (rhs Direct [u]) M (m::P::xs)) as [f [x h]].
    rewrite h,expand_core. unfold whnf_core_step. destruct (core_spine _ _);reflexivity.
  - exact (@branch_round ds Direct ps k false g [u] M m P xs).
Qed.

Lemma active k X h :
  (forall n, n < S k -> @reflect ds ps g E d n) ->
  read ps d e = Some X -> core (S (S k)) ds ps g e = Accept h ->
  @prefix ds ps g E d e h.
Proof.
  intros ih rd run.
  assert (rt : exists R, read ps d t = Some R).
  { destruct (@read_prefix ps d xs (redex u M m i t) X rd) as [Z r].
    change (read ps d (EApp (ExecutableIota.start Direct [u] M m i) t) = Some Z) in r.
    cbn [read] in r. destruct (read ps d t);[eauto|].
    destruct (read ps d (ExecutableIota.start Direct [u] M m i));discriminate. }
  destruct rt as [R rt].
  destruct (@demands ds ps g hit u ok M m i t xs k h run) as [z r].
  destruct (@loop ds ps g tr E d formed state k (ih k (le_n _)) limit t R z rt r)
    as (_ & good & a & path).
  assert (cap : turns a <= limit).
  { pose proof (exact_cost (no_nat formed) hit path limit k) as q.
    change (whnf_loop limit (checker k ds ps) k ds ps g t = Accept z) in r.
    rewrite r in q. destruct (Nat.leb_spec (turns a) limit);[assumption|discriminate]. }
  pose proof (@typed ds ps g tr E d formed state hit _ _ _ path) as eq.
  destruct (field_at z) as [P|] eqn:ctor.
  - pose proof (field_shape hit good ctor) as id. subst z.
    rewrite (residual r) in run.
    pose proof (@FamilyStream.tail ds tr E ps formed state hit d u M m i t P xs eq) as step.
    destruct (step _ rd) as [Y [readY _]]. destruct k as [|j]; [discriminate|].
    destruct (ih j ltac:(lia) _ _ h readY run) as [v w f sub plug].
    constructor;[assumption|assumption|assumption|exact (compose step sub)|].
    intros y b rest. destruct (plug _ _ rest) as [b' ext].
    exists (fork a b'). exact (@node _ _ _ u M m i t P xs y a b' ok path cap ext).
  - destruct (eq _ rt) as [Z [rz _]].
    pose proof (stuck path cap rz ctor) as cost.
    rewrite cost in run. unfold timed in run. destruct (_ <=? _);try discriminate.
    injection run as <-. apply (identity (j:=S (need a)));[| |assumption].
    + unfold settled,e. rewrite spine_apps. exact I.
    + unfold checked,e. rewrite spine_apps.
      exists (recAt Direct true). exact (@rec_get ds Direct ps u hit ok).
Qed.
End Active.

Print Assumptions read_prefix.
Print Assumptions stuck.
Print Assumptions residual.
Print Assumptions active.
