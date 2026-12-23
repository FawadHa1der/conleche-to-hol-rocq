(** A call-by-name observer internal to the untyped source.
    Success discards the returned closure and produces exactly identity.
    Each source contraction forces a nonempty weak-head path, so a
    terminating observation also certifies source termination. *)
From Stdlib Require Import Arith Lia.
From LeanPort Require Import PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead Scope.
Set Implicit Arguments.
Unset Strict Implicit.

Module CBN.
Local Abbreviation term := (tm unit).
Local Abbreviation closed := (@Arrows.scoped unit 0).
Local Abbreviation path := (VRTClosure wh_step).

(** return f k = k f
    enter f x k = f (fun g => g x k)

    Factoring both operations into closed combinators keeps all source
    de Bruijn indices unchanged in the translation. *)
Definition ret := lam tt (lam tt (app (var 0) (var 1))).
Definition enter := lam tt (lam tt (lam tt
  (app (var 2) (lam tt (app (app (var 0) (var 2)) (var 1)))))).
Definition stop := lam tt identity.

Fixpoint cps (t : term) : term :=
  match t with
  | var i => var i
  | lam _ b => app ret (lam tt (cps b))
  | app f x => app (app enter (cps f)) (cps x)
  end.

Lemma cps_scoped t : forall n, scoped n t -> scoped n (cps t).
Proof.
  induction t; intros n h; cbn [cps scoped ret enter] in *.
  - exact h.
  - split; [split; lia|now apply IHt].
  - destruct h. split; [split; [repeat split; lia|now apply IHt1]|now apply IHt2].
Qed.

Lemma weaken (t:term) : forall n, scoped n t -> scoped (S n) t.
Proof. induction t; intros n h; cbn in *; intuition auto with arith. Qed.

Lemma lift_closed (t:term) : forall n, scoped n t -> lift n t = t.
Proof.
  induction t; intros n h; cbn [lift scoped] in *.
  - now rewrite (proj2 (Nat.leb_gt _ _) h).
  - now rewrite (IHt _ h).
  - now rewrite (IHt1 _ (proj1 h)), (IHt2 _ (proj2 h)).
Qed.

Lemma sub_closed (t:term) : forall n x, scoped n t -> sub n x t = t.
Proof.
  induction t; intros n x h; cbn [sub scoped] in *.
  - rewrite (proj2 (Nat.eqb_neq i n) ltac:(lia)), (proj2 (Nat.ltb_ge n i) ltac:(lia)).
    reflexivity.
  - now rewrite (IHt _ _ h).
  - now rewrite (IHt1 _ _ (proj1 h)), (IHt2 _ _ (proj2 h)).
Qed.

Lemma cps_sub x : closed x ->
  forall b d, sub d (cps x) (cps b) = cps (sub d x b).
Proof.
  intro hx. induction b; intro d.
  - cbn [cps sub]. destruct (Nat.eqb i d); reflexivity.
  - cbn [cps]. change (app (sub d (cps x) ret)
      (lam tt (sub (S d) (lift 0 (cps x)) (cps b))) =
      app ret (lam tt (cps (sub (S d) (lift 0 x) b)))).
    rewrite (@sub_closed ret d (cps x) ltac:(cbn; lia)).
    rewrite (@lift_closed _ _ hx), (@lift_closed _ _ (@cps_scoped _ _ hx)), IHb. reflexivity.
  - change (app (app (sub d (cps x) enter) (sub d (cps x) (cps b1)))
      (sub d (cps x) (cps b2)) = app (app enter (cps (sub d x b1))) (cps (sub d x b2))).
    rewrite (@sub_closed enter d (cps x) ltac:(cbn; lia)), IHb1, IHb2. reflexivity.
Qed.

(** [frame] is used only with closed components. [run] precomputes the
    administrative steps on the operator spine of a closed program. *)
Definition frame (a k:term) := lam tt (app (app (var 0) a) k).
Fixpoint run (t k:term) : term :=
  match t with
  | var i => app (var i) k
  | lam _ b => app k (lam tt (cps b))
  | app f x => run f (frame (cps x) k)
  end.

Lemma frame_closed a k : closed a -> closed k -> closed (frame a k).
Proof. intros ha hk. split; [split; [apply le_n|now apply weaken]|now apply weaken]. Qed.

Lemma run_closed t : closed t -> forall k, closed k -> closed (run t k).
Proof.
  induction t as [i|[] b ih|f ih x _]; intros h k hk.
  - split; assumption.
  - split; [exact hk|apply cps_scoped; exact h].
  - apply ih; [exact (proj1 h)|apply frame_closed; [apply cps_scoped; exact (proj2 h)|exact hk]].
Qed.

Lemma return_path f k : closed f -> path (app (app ret f) k) (app k f).
Proof.
  intro hf. refine (VRTC_head (wh_app k (wh_beta _ f)) _).
  cbn [sub lift Nat.eqb Nat.ltb]. rewrite (@lift_closed _ _ hf).
  pose proof (wh_beta (app (var 0) f) k) as h.
  cbn [sub Nat.eqb] in h. rewrite (@sub_closed _ _ k hf) in h.
  exact (VRTC_single h).
Qed.

Lemma enter_path f x k : closed f -> closed x -> closed k ->
  path (app (app (app enter f) x) k) (app f (frame x k)).
Proof.
  intros hf hx hk.
  refine (VRTC_head (wh_app k (wh_app x (wh_beta _ f))) _).
  cbn [sub lift Nat.eqb Nat.ltb]. rewrite !(@lift_closed _ _ hf).
  refine (VRTC_head (wh_app k (wh_beta _ x)) _).
  cbn [sub lift Nat.eqb Nat.ltb]. rewrite !(@lift_closed _ _ hx).
  rewrite (@sub_closed _ 1 _ (@weaken _ _ hf)).
  refine (VRTC_single _).
  pose proof (wh_beta (app f (lam tt (app (app (var 0) x) (var 1)))) k) as h.
  cbn [sub Nat.eqb Nat.ltb] in h.
  rewrite (@sub_closed _ _ k hf), (@sub_closed _ 1 _ (@weaken _ _ hx)) in h.
  rewrite (@lift_closed _ _ hk) in h.
  exact h.
Qed.

Lemma administrative t : closed t ->
  forall k, closed k -> path (app (cps t) k) (run t k).
Proof.
  induction t as [i|[] b ih|f ih x _]; intros h k hk.
  - exact VRTC_rfl.
  - apply return_path. apply cps_scoped. exact h.
  - destruct h as [hf hx]. refine (VRTC_trans (@enter_path _ _ k _ _ hk) _).
    + now apply cps_scoped.
    + now apply cps_scoped.
    + apply ih; [exact hf|]. apply frame_closed; [now apply cps_scoped|exact hk].
Qed.

Lemma wh_closed t u : wh_step t u -> closed t -> closed u.
Proof.
  intro h. assert (s : Arrows.step t u) by (induction h; now constructor).
  exact (@scoped_step t u s 0).
Qed.

Definition advance (u t : term) := exists z, wh_step t z /\ path z u.

(** One source step consumes at least the continuation dispatch and
    a beta contraction of the closure, followed by administrative steps. *)
Theorem run_step t u : wh_step t u -> closed t -> forall k, closed k ->
  advance (run u k) (run t k).
Proof.
  intro h. induction h as [b x|f g x h ih]; intros ct k ck.
  - destruct ct as [cb cx]. pose proof (@cps_scoped _ _ cx) as ca.
    set (F := lam tt (cps b)).
    exists (app (app F (cps x)) k). split.
    + pose proof (wh_beta (app (app (var 0) (cps x)) k) F) as p.
      cbn [sub Nat.eqb] in p. rewrite (@sub_closed _ _ F ca), (@sub_closed _ _ F ck) in p.
      exact p.
    + refine (VRTC_head (wh_app k (wh_beta (cps b) (cps x))) _).
      rewrite (cps_sub cx). apply administrative; [|assumption].
      exact (wh_closed (wh_beta b x) (conj cb cx)).
  - destruct ct as [cf cx]. apply ih; [exact cf|].
    apply frame_closed; [now apply cps_scoped|assumption].
Qed.

Lemma progress t : closed t ->
  (exists b, t = lam tt b) \/ (exists u, wh_step t u).
Proof.
  induction t as [i|[] b _|f ih x _]; intro ct.
  - cbn in ct. lia.
  - left. now exists b.
  - right. destruct (ih (proj1 ct)) as [[b ->]|[g h]].
    + eexists. apply wh_beta.
    + eexists. apply wh_app. exact h.
Qed.

Lemma determ t u v : wh_step t u -> wh_step t v -> u = v.
Proof.
  intros s. revert v. induction s; intros v h; inversion h; subst; auto.
  - match goal with h : wh_step (lam _ _) _ |- _ => inversion h end.
  - match goal with h : wh_step (lam _ _) _ |- _ => inversion h end.
  - f_equal. auto.
Qed.

Lemma halts_acc t : wh_halts t -> Acc advance t.
Proof.
  intros [u [r n]]. apply VRTC_to_hd in r. revert n.
  induction r as [t|t y z h _ ih]; intro n; constructor.
  - intros v [w [s _]]. exact (False_rect _ (n w s)).
  - intros v [w [s p]]. replace w with y in p by (exact (determ h s)).
    specialize (ih n). apply VRTC_to_hd in p. inversion p; subst; [assumption|].
    eapply Acc_inv; [exact ih|]. eexists. split; [eassumption|now apply VRTC_of_hd].
Qed.
End CBN.

Definition observe t := CBN.run t CBN.stop.

Lemma observe_scoped t : Arrows.scoped 0 t -> Arrows.scoped 0 (observe t).
Proof. intro h. apply CBN.run_closed; [exact h|cbn; lia]. Qed.

Theorem observe_returns t : Arrows.scoped 0 t -> wh_halts t ->
  VRTClosure wh_step (observe t) identity.
Proof.
  intros ct [u [p n]]. apply VRTC_to_hd in p.
  revert ct n. induction p as [t|t y z h _ ih]; intros ct n.
  - destruct (CBN.progress ct) as [[b ->]|[v s]].
    + exact (VRTC_single (wh_beta identity (lam tt (CBN.cps b)))).
    + exact (False_rect _ (n v s)).
  - destruct (CBN.run_step h ct (k:=CBN.stop) ltac:(cbn; lia)) as [s [a b]].
    exact (VRTC_head a (VRTC_trans b (ih (CBN.wh_closed h ct) n))).
Qed.

Theorem observe_reflect t : Arrows.scoped 0 t -> wh_halts (observe t) ->
  wh_halts t.
Proof.
  intros ct halt. apply CBN.halts_acc in halt.
  remember (observe t) as a eqn:E. revert t ct E.
  induction halt as [a _ ih]. intros t ct ->.
  destruct (CBN.progress ct) as [[b ->]|[u h]].
  - exists (lam tt b). split; [exact VRTC_rfl|intros v p; inversion p].
  - pose proof (CBN.run_step h ct (k:=CBN.stop) ltac:(cbn; lia)) as q.
    destruct (ih _ q u (CBN.wh_closed h ct) eq_refl) as [v [p n]].
    exists v. split; [exact (VRTC_head h p)|exact n].
Qed.
Print Assumptions CBN.run_step.
Print Assumptions observe_scoped.
Print Assumptions observe_returns.
Print Assumptions observe_reflect.
