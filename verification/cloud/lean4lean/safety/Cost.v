(** Exact weak-head cost of the observation. Count contractions, including
    continuation dispatch. A left spine already compiled into frames at
    entry saves three contractions per pending argument. *)
From Stdlib Require Import Arith Lia List.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead Observe Stuck Guard Halting.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Cost.
Import CBN.
Local Abbreviation closed := (@Arrows.scoped unit 0).

Inductive counted {A : Type} (R : A -> A -> Prop) : nat -> A -> A -> Prop :=
| done x : counted R 0 x x
| tick n x y z : R x y -> counted R n y z -> counted R (S n) x z.
Arguments done {A R} x.
Arguments tick {A R n x y z} _ _.

Section Paths.
Context {A : Type} {R : A -> A -> Prop}.

Lemma once x y : R x y -> counted R 1 x y.
Proof. intro h. exact (tick h (done y)). Qed.

Lemma chain n m x y z :
  counted R n x y -> counted R m y z -> counted R (n + m) x z.
Proof.
  intros h k. induction h as [a|l a b c r _ ih]; [exact k|].
  exact (tick r (ih k)).
Qed.

Lemma forget n x y : counted R n x y -> VRTClosure R x y.
Proof. induction 1; [exact VRTC_rfl|now eapply VRTC_head; eassumption]. Qed.

Lemma measure x y : VRTClosure R x y -> exists n, counted R n x y.
Proof.
  induction 1 as [|y z _ [n p] h].
  - exists 0. constructor.
  - exists (n+1). exact (chain p (once h)).
Qed.

Lemma unique n x y :
  counted R n x y -> (forall z, ~ R y z) ->
  (forall a b c, VRTClosure R x a -> R a b -> R a c -> b = c) ->
  forall m, counted R m x y -> n = m.
Proof.
  induction 1 as [x|n x y z r p ih]; intros nf det m q; inversion q; subst;
    try reflexivity; try solve [exfalso; eapply nf; eassumption].
  match goal with s : R x ?v, tail : counted R _ ?v z |- _ =>
    replace v with y in tail by (exact (det _ _ _ VRTC_rfl r s));
    f_equal; refine (ih nf _ _ tail)
  end.
  intros a b c h. exact (det a b c (VRTC_head r h)).
Qed.
End Paths.

Local Abbreviation source := (counted wh_step).

Fixpoint spine (t : tm unit) : nat :=
  match t with app f _ => S (spine f) | _ => 0 end.

Lemma ret_cost f k : closed f -> source 2 (app (app ret f) k) (app k f).
Proof.
  intro hf. refine (tick (wh_app k (wh_beta _ f)) _).
  cbn [sub lift Nat.eqb Nat.ltb]. rewrite (@lift_closed _ _ hf).
  pose proof (wh_beta (app (var 0) f) k) as h.
  cbn [sub Nat.eqb] in h. rewrite (@sub_closed _ _ k hf) in h.
  exact (once h).
Qed.

Lemma enter_cost f x k : closed f -> closed x -> closed k ->
  source 3 (app (app (app enter f) x) k) (app f (frame x k)).
Proof.
  intros hf hx hk.
  refine (tick (wh_app k (wh_app x (wh_beta _ f))) _).
  cbn [sub lift Nat.eqb Nat.ltb]. rewrite !(@lift_closed _ _ hf).
  refine (tick (wh_app k (wh_beta _ x)) _).
  cbn [sub lift Nat.eqb Nat.ltb]. rewrite !(@lift_closed _ _ hx).
  rewrite (@sub_closed _ 1 _ (@weaken _ _ hf)).
  pose proof (wh_beta (app f (lam tt (app (app (var 0) x) (var 1)))) k) as h.
  cbn [sub Nat.eqb Nat.ltb] in h.
  rewrite (@sub_closed _ _ k hf), (@sub_closed _ 1 _ (@weaken _ _ hx)) in h.
  rewrite (@lift_closed _ _ hk) in h. exact (once h).
Qed.

Lemma setup t : closed t -> forall k, closed k ->
  source (3 * spine t + 2) (app (cps t) k) (run t k).
Proof.
  induction t as [i|[] b ih|f ih x _]; intros h k hk.
  - cbn in h. lia.
  - apply ret_cost. apply cps_scoped. exact h.
  - destruct h as [hf hx]. cbn [spine].
    replace (3 * S (spine f) + 2) with (3 + (3 * spine f + 2)) by lia.
    refine (chain (@enter_cost _ _ k _ _ hk) _).
    + now apply cps_scoped.
    + now apply cps_scoped.
    + apply ih; [exact hf|]. apply frame_closed; [now apply cps_scoped|exact hk].
Qed.

(** At a root redex, dispatch and substitution cost two, then setup
    charges for the newly exposed spine. Steps under a pending argument
    add one to both spine lengths, so their difference is unchanged. *)
Theorem one_step t u : wh_step t u -> closed t -> forall k, closed k ->
  exists m, source m (run t k) (run u k) /\ m + 3 * spine t = 7 + 3 * spine u.
Proof.
  intro h. induction h as [b x|f g x h ih]; intros ct k ck.
  - destruct ct as [cb cx]. pose proof (@cps_scoped _ _ cx) as ca.
    set (F := lam tt (cps b)).
    exists (S (S (3 * spine (sub 0 x b) + 2))). split; [|cbn [spine]; lia].
    pose proof (wh_beta (app (app (var 0) (cps x)) k) F) as p.
    cbn [sub Nat.eqb] in p. rewrite (@sub_closed _ _ F ca), (@sub_closed _ _ F ck) in p.
    refine (tick p (tick (wh_app k (wh_beta (cps b) (cps x))) _)).
    rewrite (cps_sub cx). apply setup; [|assumption].
    exact (wh_closed (wh_beta b x) (conj cb cx)).
  - destruct ct as [cf cx].
    destruct (ih cf (frame (cps x) k) (frame_closed (@cps_scoped _ _ cx) ck))
      as [m [cost eq]].
    exists m. split; [exact cost|cbn [spine]; lia].
Qed.

Definition source_time t n :=
  exists u, source n t u /\ (forall v, ~ wh_step u v).

Theorem observe_cost t n : closed t -> source_time t n ->
  exists m, source m (observe t) identity /\ m + 3 * spine t = 7 * n + 1.
Proof.
  intros ct [u [r nf]]. revert ct nf.
  induction r as [t|n t y z h _ ih]; intros ct nf.
  - destruct (CBN.progress ct) as [[b ->]|[v s]].
    + exists 1. split; [exact (once (wh_beta identity (lam tt (cps b))))|reflexivity].
    + exact (False_rect _ (nf v s)).
  - destruct (one_step h ct (k:=stop) ltac:(cbn; lia)) as [a [p ep]].
    destruct (ih (wh_closed h ct) nf) as [b [q eq]].
    exists (a+b). split; [exact (chain p q)|lia].
Qed.

Section Target.
Context (E : VEnv) (pat : VPatRel).
Local Abbreviation red := (VWHRed E 0 pat []).
Local Abbreviation target := (counted red).

Lemma guard_cost n t u x : source n t u -> target n (guard t x) (guard u x).
Proof.
  induction 1 as [t|n t y z r _ ih]; [constructor|].
  exact (tick (VWHR_app x (render_wh E 0 pat [] r)) ih).
Qed.

Theorem instrument_cost t n : closed t -> source_time t n ->
  exists m, target m (instrument t) stuck /\ m + 3 * spine t = 7 * n + 3.
Proof.
  intros ct h. destruct (observe_cost ct h) as [k [r eq]].
  exists (k+2). split; [|lia].
  refine (chain (guard_cost trigger r) (tick _ (once (fire E pat)))).
  apply VWHR_beta.
Qed.

Lemma pure_head x y : red x y -> constant_free x ->
  VWHRed E 0 vpat_empty [] x y.
Proof.
  induction 1 as [f g x _ ih|f a b major _ _|A b x|p r e ls m _ pm _]; intros free.
  - apply VWHR_app, ih. exact (proj1 free).
  - exfalso. exact (constant_free_no_major (proj1 free) major).
  - apply VWHR_beta.
  - exfalso. exact (constant_free_no_match free pm).
Qed.

Lemma deterministic t : closed t ->
  forall a b c, VRTClosure red (instrument t) a -> red a b -> red a c -> b = c.
Proof.
  intros ct a b c r h k. assert (constant_free a) as pure.
  { apply (instrument_paths pat ct) in r.
    destruct r as [[u [_ <-]]|[_ [->| ->]]].
    - exact (conj (render_free _) (conj (render_free dup) I)).
    - exact (conj (render_free dup) I).
    - exact (conj I I). }
  exact (VWHRed_vpat_empty_determ (pure_head h pure) (pure_head k pure)).
Qed.

(** Equality in both directions, including arbitrary pattern relations.
    A budget hit or an infinite computation gives no finite time witness. *)
Theorem instrument_exact t m : closed t ->
  (target m (instrument t) stuck <->
   exists n, source_time t n /\ m + 3 * spine t = 7 * n + 3).
Proof.
  intro ct. split.
  - intro path. pose proof (proj1 (proj1 (@final_exact E pat t ct stuck)
        (conj (forget path) (@stuck_normal E 0 pat [])))) as halt.
    destruct halt as [u [r nf]]. destruct (measure r) as [n p].
    assert (src : source_time t n) by (now exists u).
    destruct (instrument_cost ct src) as [k [q eq]].
    exists n. split; [exact src|].
    now rewrite (unique path (@stuck_normal E 0 pat []) (deterministic ct) q).
  - intros [n [src eq]]. destruct (instrument_cost ct src) as [k [q e]].
    replace m with k by lia. exact q.
Qed.
End Target.
End Cost.

Print Assumptions Cost.once.
Print Assumptions Cost.chain.
Print Assumptions Cost.forget.
Print Assumptions Cost.measure.
Print Assumptions Cost.unique.
Print Assumptions Cost.ret_cost.
Print Assumptions Cost.enter_cost.
Print Assumptions Cost.setup.
Print Assumptions Cost.one_step.
Print Assumptions Cost.observe_cost.
Print Assumptions Cost.guard_cost.
Print Assumptions Cost.instrument_cost.
Print Assumptions Cost.pure_head.
Print Assumptions Cost.deterministic.
Print Assumptions Cost.instrument_exact.
