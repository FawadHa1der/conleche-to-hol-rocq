(** The graph of the full five-argument recursor. *)
From Joint Require Export MarkedEval PromoteGraph FibrePick.
Set Implicit Arguments.
Unset Strict Implicit.

Definition emp : Val := fun _ => False.
Definition family S := lam (T S) (fun _ => emp).
Definition mot S H := pi (T S) (fun i => pi (app (family S) i) (fun _ => H)).
Definition fib M i t := app (app M i) t.
Definition typ S H := pi (mot S H) (fun M =>
  pi (fib M (P S) emp) (fun x => pi (fib M (Q S) emp) (fun y =>
    pi (T S) (fun i => pi (app (family S) i) (fun t => fib M i t))))).
Definition rec S H := lam (mot S H) (fun M =>
  lam (fib M (P S) emp) (fun x => lam (fib M (Q S) emp) (fun y =>
    lam (T S) (fun i => lam (app (family S) i) (fun t => pick (fib M i t) i x y))))).

Lemma app_regular F X : regular F -> regular X ->
  regular (fun s => app (F s) (X s)).
Proof.
  intros f x. split.
  - intros s t h. exact (app_mono (increasing f h) (increasing x h)).
  - intros J p s h j. eapply eqv_trans.
    + exact (app_congr (directed f h j) (directed x h j)).
    + exact (app_sup (regular_chain f h) (regular_chain x h)).
Qed.

(** Inside the innermost lambda the assignment has the five entries
    t, i, y, x, M in that order. Discharge one binder at a time. *)
Definition pick_body (s : Assignment) :=
  pick (fib (s 4) (s 1) (s 0)) (s 1) (s 3) (s 2).
Definition bind_major S (s : Assignment) :=
  lam (app (family S) (s 0)) (fun t => pick_body (push s t)).
Definition bind_index S (s : Assignment) :=
  lam (T S) (fun i => bind_major S (push s i)).
Definition bind_right S (s : Assignment) :=
  lam (fib (s 1) (Q S) emp) (fun y => bind_index S (push s y)).
Definition bind_left S (s : Assignment) :=
  lam (fib (s 0) (P S) emp) (fun x => bind_right S (push s x)).

Local Abbreviation bind := (regular_bind (@lam_mono) (@lam_sup)).
Local Abbreviation empty := (fun _ : nat => emp).

Lemma pick_body_regular : regular pick_body.
Proof.
  exact (pick_regular
    (app_regular (app_regular (regular_index 4) (regular_index 1)) (regular_index 0))
    (regular_index 1) (regular_index 3) (regular_index 2)).
Qed.

Lemma major_regular S : regular (bind_major S).
Proof.
  exact (bind (app_regular (regular_fixed (family S)) (regular_index 0)) pick_body_regular).
Qed.

Lemma index_regular S : regular (bind_index S).
Proof. exact (bind (regular_fixed (T S)) (major_regular S)). Qed.

Lemma right_regular S : regular (bind_right S).
Proof.
  exact (bind (app_regular (app_regular (regular_index 1) (regular_fixed (Q S)))
    (regular_fixed emp)) (index_regular S)).
Qed.

Lemma left_regular S : regular (bind_left S).
Proof.
  exact (bind (app_regular (app_regular (regular_index 0) (regular_fixed (P S)))
    (regular_fixed emp)) (right_regular S)).
Qed.

Theorem rec_el S H : El (typ S H) (rec S H).
Proof.
  unfold typ, rec.
  apply lam_el; [exact (@regular_cont _ empty (left_regular S))|].
  intros M _. apply lam_el; [exact (@regular_cont _ (push empty M) (right_regular S))|].
  intros x _. apply lam_el; [exact (@regular_cont _ (push (push empty M) x) (index_regular S))|].
  intros y _. apply lam_el;
    [exact (@regular_cont _ (push (push (push empty M) x) y) (major_regular S))|].
  intros i _. apply lam_el;
    [exact (@regular_cont _ (push (push (push (push empty M) x) y) i) pick_body_regular)|].
  intros t _. apply pick_el.
Qed.

Lemma beta_next A b x f :
  continuous b -> El A x -> eqv f (lam A b) -> eqv (app f x) (b x).
Proof.
  intros c h e. exact (eqv_trans (app_congr e (eqv_refl x)) (beta c h)).
Qed.

Theorem rec_beta S H M x y i t :
  El (mot S H) M -> El (fib M (P S) emp) x -> El (fib M (Q S) emp) y ->
  El (T S) i -> El (app (family S) i) t ->
  eqv (app (app (app (app (app (rec S H) M) x) y) i) t) (pick (fib M i t) i x y).
Proof.
  intros hM hx hy hi ht.
  pose proof (beta (@regular_cont _ empty (left_regular S)) hM) as m.
  pose proof (beta_next (@regular_cont _ (push empty M) (right_regular S)) hx m) as l.
  pose proof (beta_next (@regular_cont _ (push (push empty M) x) (index_regular S)) hy l) as r.
  pose proof (beta_next (@regular_cont _ (push (push (push empty M) x) y)
    (major_regular S)) hi r) as j.
  exact (beta_next (@regular_cont _ (push (push (push (push empty M) x) y) i)
    pick_body_regular) ht j).
Qed.

Print Assumptions app_regular.
Print Assumptions pick_body_regular.
Print Assumptions major_regular.
Print Assumptions index_regular.
Print Assumptions right_regular.
Print Assumptions left_regular.
Print Assumptions rec_el.
Print Assumptions beta_next.
Print Assumptions rec_beta.
