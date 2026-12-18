(** A binary label and a family of pointed codes on a possibly empty
    index set. A dependent pair is implemented as a function on Prop.
    The universe bound uses only Π-closure, separation and monotonicity. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes.
Set Implicit Arguments.

Section Families.
Context {V : Type} `{ST : SetTheory V}.

Definition famCode (P : Prop) (X : V) (F : V -> V) : V :=
  graph (fun k => iteV (k = empty) (iteV P unitSet empty) (graph F X)) (univ 0).

Definition famGet (c x : V) := app (app c unitSet) x.

Lemma famGet_code {P X F x} :
  x ∈ˢ X -> famGet (famCode P X F) x = F x.
Proof.
  intro h. unfold famGet, famCode.
  now rewrite (app_graph unitSet_mem_univ_zero), (iteV_false _ _ unitSet_ne_empty),
              (app_graph h).
Qed.

Lemma famCode_congr {P Q : Prop} {X : V} {F G : V -> V} :
  (P <-> Q) -> (forall x, x ∈ˢ X -> F x = G x) ->
  famCode P X F = famCode Q X G.
Proof.
  intros e h. unfold famCode. rewrite (graph_congr h).
  assert (iteV P unitSet empty = iteV Q unitSet empty).
  { apply iteV_congr; auto. }
  now rewrite H.
Qed.

Lemma famCode_tag {P Q : Prop} {X Y : V} {F G : V -> V} :
  famCode P X F = famCode Q Y G -> (P <-> Q).
Proof.
  unfold famCode. intro e. apply (f_equal (fun g => app g empty)) in e.
  cbn beta in e. rewrite !(app_graph (empty_mem_univ 0)),
    !(iteV_true _ _ (eq_refl empty)) in e.
  split; intro h.
  - destruct (classic_em Q) as [k|k]; [exact k|].
    rewrite (iteV_true _ _ h), (iteV_false _ _ k) in e.
    exact (False_rect _ (unitSet_ne_empty e)).
  - destruct (classic_em P) as [k|k]; [exact k|].
    rewrite (iteV_true _ _ h), (iteV_false _ _ k) in e.
    exact (False_rect _ (unitSet_ne_empty (eq_sym e))).
Qed.

Definition famUniverse (n : nat) (X : V) (R : V -> V -> Prop) :=
  sep (piSet (univ 0) (fun k =>
    iteV (k = empty) (univ 0) (piSet X (fun _ => pointedUniverse (S (S n))))))
    (fun c =>
      (forall x, x ∈ˢ X -> famGet c x ∈ˢ pointedUniverse (S (S n)) /\
                             (n = 0 -> decode (famGet c x) ∈ˢ univ 0)) /\
      (forall x y, x ∈ˢ X -> y ∈ˢ X -> R x y -> famGet c x = famGet c y)).

Theorem famCode_in {P : Prop} {X : V} {F : V -> V} {n : nat} {R : V -> V -> Prop} :
  (forall x, x ∈ˢ X -> F x ∈ˢ pointedUniverse (S (S n)) /\
                         (n = 0 -> decode (F x) ∈ˢ univ 0)) ->
  (forall x y, x ∈ˢ X -> y ∈ˢ X -> R x y -> F x = F y) ->
  famCode P X F ∈ˢ famUniverse n X R.
Proof.
  intros h k. unfold famUniverse. apply mem_sep. split.
  - unfold famCode. apply graph_mem_piSet. intros z _.
    destruct (classic_em (z = empty)) as [hz|hz].
    + rewrite !(iteV_true _ _ hz). destruct (classic_em P) as [hp|hp].
      * rewrite (iteV_true _ _ hp). exact unitSet_mem_univ_zero.
      * rewrite (iteV_false _ _ hp). apply empty_mem_univ.
    + rewrite !(iteV_false _ _ hz). apply graph_mem_piSet.
      intros x hx. exact (proj1 (h x hx)).
  - split.
    + intros x hx. rewrite (famGet_code hx). exact (h x hx).
    + intros x y hx hy hxy. rewrite (famGet_code hx), (famGet_code hy).
      exact (k x y hx hy hxy).
Qed.

Theorem in_fam {c n X R} :
  c ∈ˢ famUniverse n X R ->
  (forall x, x ∈ˢ X -> famGet c x ∈ˢ pointedUniverse (S (S n)) /\
                         (n = 0 -> decode (famGet c x) ∈ˢ univ 0)) /\
  (forall x y, x ∈ˢ X -> y ∈ˢ X -> R x y -> famGet c x = famGet c y).
Proof. unfold famUniverse. intro h. apply mem_sep in h. exact (proj2 h). Qed.

Theorem famUniverse_intro n X R :
  X ∈ˢ univ 2 -> famUniverse n X R ∈ˢ univ (S (S (S (S n)))).
Proof.
  intro hx. unfold famUniverse. apply sep_mem_univ.
  apply piSet_mem_univ; [lia| |].
  - apply (univ_mono (m := 1)); [lia|apply univ_mem_succ].
  - intros k _. destruct (classic_em (k = empty)) as [h|h].
    + rewrite (iteV_true _ _ h). apply (univ_mono (m := 1)); [lia|apply univ_mem_succ].
    + rewrite (iteV_false _ _ h). apply piSet_mem_univ; [lia| |].
      * apply (univ_mono (m := 2)); [lia|exact hx].
      * intros x _. unfold pointedUniverse. apply sep_mem_univ.
        apply piSet_mem_univ; [lia| |].
        -- apply (univ_mono (m := 2)); [lia|apply univ_mem_succ].
        -- intros. apply univ_mem_succ.
Qed.

Theorem famUniverse_point n X R :
  famCode False X (fun _ => truthCode) ∈ˢ famUniverse n X R.
Proof.
  apply famCode_in; [|intros; reflexivity]. intros x _. split.
  - apply truth_in.
  - intros _. unfold truthCode. rewrite decode_code. exact unitSet_mem_univ_zero.
Qed.

Theorem famUniverse_strict n X R : Strict (famUniverse n X R).
Proof.
  split.
  - intro h. pose proof (famUniverse_point n X R) as hx.
    rewrite h in hx. exact (graph_not_mem_pt hx).
  - unfold famUniverse. intro h. apply mem_sep in h.
    exact (ne_pt_of_mem_piSet (proj1 h) eq_refl).
Qed.

Theorem famUniverse_congr {n X} {R R' : V -> V -> Prop} :
  (forall x y, R x y <-> R' x y) -> famUniverse n X R = famUniverse n X R'.
Proof.
  intro h. apply ext. intro z. unfold famUniverse. rewrite !mem_sep.
  split; intros [hc [hx he]]; split; [exact hc| |exact hc|]; split; try exact hx.
  - intros x y h1 h2 h3. exact (he _ _ h1 h2 (proj2 (h x y) h3)).
  - intros x y h1 h2 h3. exact (he _ _ h1 h2 (proj1 (h x y) h3)).
Qed.
End Families.

Print Assumptions famGet_code.
Print Assumptions famCode_tag.
Print Assumptions famCode_in.
Print Assumptions famUniverse_intro.
