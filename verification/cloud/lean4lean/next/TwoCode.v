(** Adapted from SepCode. The two lowest layers are described by
    the joint head/rank computation, independently of the table. *)
From Joint Require Export TwoMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Rel := VExpr -> VExpr -> Prop.
Definition Ext (R T : Rel) : Prop := forall x y, R x y <-> T x y.
Definition full : Rel := fun _ _ => True.

Record PER (ls:list nat) (R : Rel) : Prop := {
  per_sym : forall x y, R x y -> R y x;
  per_trans : forall x y z, R x y -> R y z -> R x z;
  per_wh : forall x x' y y', Same ls x x' -> Same ls y y' -> R x y -> R x' y'
}.

Lemma per_left {ls} (R : Rel) x y : PER ls R -> R x y -> R x x.
Proof. intros P H. eapply per_trans; [apply P|apply H|eapply per_sym; eauto]. Qed.

Lemma per_right {ls} (R : Rel) x y : PER ls R -> R x y -> R y y.
Proof. intros P H. eapply per_left; [apply P|eapply per_sym; eauto]. Qed.

Lemma ext_refl R : Ext R R.
Proof. intros x y; reflexivity. Qed.

Lemma ext_sym R T : Ext R T -> Ext T R.
Proof. intros E x y; symmetry; apply E. Qed.

Lemma ext_trans R T V : Ext R T -> Ext T V -> Ext R V.
Proof. intros E F x y; transitivity (T x y); auto. Qed.

Lemma per_ext {ls} R T : PER ls R -> Ext R T -> PER ls T.
Proof.
  intros P E. constructor.
  - intros x y H; apply E. eapply per_sym; [apply P|apply E; exact H].
  - intros x y z H K; apply E. eapply per_trans with (y:=y);
      [apply P|apply E; exact H|apply E; exact K].
  - intros x x' y y' X Y H; apply E. eapply per_wh;
      [apply P|apply X|apply Y|apply E; exact H].
Qed.

Lemma per_full ls : PER ls full.
Proof. constructor; unfold full; auto. Qed.

Definition arrows (R : Rel) (F : VExpr -> Rel) : Rel :=
  fun f g => forall x y, R x y -> F x (VApp f x) (VApp g y).

Lemma arrows_ext {ls} R T F G : PER ls R -> Ext R T ->
  (forall x, R x x -> Ext (F x) (G x)) ->
  Ext (arrows R F) (arrows T G).
Proof.
  intros P E H. intros f g; split; intros K x y A.
  - apply E in A. apply H; [eapply per_left; eauto|apply K; exact A].
  - apply H; [eapply per_left; eauto|apply K; apply E; exact A].
Qed.

Definition small ls : Rel := fun x y => low ls x /\ low ls y.
Lemma per_small ls : PER ls (small ls).
Proof.
  constructor; unfold small; try tauto.
  intros x a y b e d [p q]. split; eapply same_shape; eassumption.
Qed.

Lemma low_point ls A : Shape ls A 1 -> low ls (point A).
Proof.
  intros [h [w r]]. exists (HAtom 0). split; [|constructor].
  exact (wh_point (wh_fill ls) w r).
Qed.

Inductive PCode (ls:list nat) (tab:nat -> Rel) : nat -> VExpr -> Rel -> Prop :=
| pc_zero_intro A T :
    low ls A -> Ext T full -> PCode ls tab 0 A T
| pc_one_intro A T :
    Shape ls A 1 -> Ext T (small ls) -> PCode ls tab 1 A T
| pc_atom A k T :
    Wh ls A (HAtom k) -> Ext T full -> 2 <= k -> PCode ls tab k A T
| pc_sort A u T :
    Wh ls A (HSort u) -> Ext T (tab (vlevel_eval ls u)) ->
    PER ls T -> T (point A) (point A) -> 0 < vlevel_eval ls u ->
    PCode ls tab (S (vlevel_eval ls u)) A T
| pc_pi P A B i j R F T :
    Wh ls P (HPi A B) -> PCode ls tab i A R ->
    (forall x, R x x -> PCode ls tab (S j) (vinst0 B x) (F x)) ->
    Ext T (arrows R F) -> PER ls T -> T (point P) (point P) ->
    2 <= Nat.max i (S j) -> PCode ls tab (Nat.max i (S j)) P T.

Section Basic.
Context {ls:list nat} {tab:nat -> Rel}.

Lemma pc_per k A R : PCode ls tab k A R -> PER ls R.
Proof. destruct 1; eauto using per_ext, per_full, per_small, ext_sym. Qed.

Lemma pc_point k A R : PCode ls tab k A R -> R (point A) (point A).
Proof.
  destruct 1; try assumption.
  - apply H0. exact I.
  - apply H0. split; now apply low_point.
  - apply H0. exact I.
Qed.

Lemma pc_shape k A R : PCode ls tab k A R -> Shape ls A k.
Proof.
  induction 1 as [A T z _|A T s _|A k T h _ _|A u T h _ _ _ _|
    P A B i j R F T h a ia b ib _ _ _ _]; try assumption.
  - exists (HAtom k). split; [exact h|constructor].
  - exists (HSort u). split; [exact h|constructor].
  - destruct ia as [f [d e]]. destruct (ib _ (pc_point a)) as [g [p q]].
    exists (HPi A B). split; [exact h|eapply rank_pi; eassumption].
Qed.

Lemma pc_wh k A B R : PCode ls tab k A R -> Same ls A B -> PCode ls tab k B R.
Proof.
  destruct 1; intros e.
  - eapply pc_zero_intro; [eapply same_shape; eassumption|assumption].
  - eapply pc_one_intro; [eapply same_shape; eassumption|assumption].
  - eapply pc_atom; eauto using same_fwd.
  - eapply pc_sort; [eauto using same_fwd|assumption|assumption| |assumption].
    eapply per_wh; eauto using same_point.
  - eapply pc_pi; [eapply same_fwd; eassumption|eassumption|eassumption|eassumption|
      assumption| |assumption]. eapply per_wh; eauto using same_point.
Qed.

Lemma pc_ext k A R T : PCode ls tab k A R -> Ext R T -> PCode ls tab k A T.
Proof.
  destruct 1; intro X.
  - eapply pc_zero_intro; eauto using ext_sym, ext_trans.
  - eapply pc_one_intro; eauto using ext_sym, ext_trans.
  - eapply pc_atom; eauto using ext_sym, ext_trans.
  - eapply pc_sort; eauto using ext_sym, ext_trans, per_ext. apply X; assumption.
  - eapply pc_pi; [eassumption|eassumption|eassumption|eauto using ext_sym, ext_trans|
      eauto using per_ext|apply X; assumption|assumption].
Qed.

Lemma pc_zero A R : PCode ls tab 0 A R -> Ext R full.
Proof. inversion 1; subst; auto; lia. Qed.
Lemma pc_one A R : PCode ls tab 1 A R -> Ext R (small ls).
Proof. inversion 1; subst; auto; lia. Qed.

Lemma pc_unique k A R : PCode ls tab k A R ->
  forall l T, PCode ls tab l A T -> k = l /\ Ext R T.
Proof.
  intro h. induction h as [A R z e|A R s e|A k R w e big|A u R w e p pt big|
    P A B i j R F T w a ia b ib e p pt big]; intros l T' t.
  - pose proof (shape_unique z (pc_shape t)) as r. subst l.
    split; [reflexivity|exact (ext_trans e (ext_sym (pc_zero t)))].
  - pose proof (shape_unique s (pc_shape t)) as r. subst l.
    split; [reflexivity|exact (ext_trans e (ext_sym (pc_one t)))].
  - pose proof (shape_unique (ex_intro _ _ (conj w (rank_atom ls k))) (pc_shape t)) as r.
    split; [assumption|]. inversion t; subst; try lia;
      match goal with W : Wh ls _ _ |- _ =>
        tryif constr_eq W w then fail 0 else
          let h := fresh in pose proof (wh_unique w W) as h; inversion h; subst
      end; eauto using ext_sym, ext_trans.
  - pose proof (shape_unique (ex_intro _ _ (conj w (rank_sort ls u))) (pc_shape t)) as r.
    split; [assumption|]. inversion t; subst; try lia;
      match goal with W : Wh ls _ _ |- _ =>
        tryif constr_eq W w then fail 0 else
          let h := fresh in pose proof (wh_unique w W) as h; inversion h; subst
      end; eauto using ext_sym, ext_trans.
  - pose proof (pc_shape (pc_pi w a b e p pt big)) as s.
    pose proof (shape_unique s (pc_shape t)) as r. split; [assumption|].
    inversion t as [| | | |P' A' B' i' j' R' F' T'' w' a' b' e' p' pt' big']; subst; try lia;
      match goal with W : Wh ls _ _ |- _ =>
        tryif constr_eq W w then fail 0 else
          let h := fresh in pose proof (wh_unique w W) as h; inversion h; subst
      end.
    destruct (ia _ _ a') as [_ eqR].
    eapply ext_trans; [exact e|]. eapply ext_trans; [|apply ext_sym; exact e'].
    eapply arrows_ext; [exact (pc_per a)|exact eqR|].
    intros x hx. exact (proj2 (ib _ hx _ _ (b' _ (proj1 (eqR _ _) hx)))).
Qed.

Lemma pc_local k A R : PCode ls tab k A R ->
  forall tab', (forall i, i < k -> tab i = tab' i) -> PCode ls tab' k A R.
Proof.
  induction 1; intros t l.
  - now apply pc_zero_intro.
  - now apply pc_one_intro.
  - now apply pc_atom.
  - eapply pc_sort; [eassumption|rewrite <- l; [eassumption|lia]|assumption|assumption|assumption].
  - eapply pc_pi; [eassumption|apply IHPCode; intros; apply l; lia|
      intros; apply H2; [assumption|intros; apply l; lia]|
      eassumption|assumption|assumption|assumption].
Qed.
End Basic.
(** The finite table at depth k answers requests strictly below k.
    Locality then identifies the answer with the canonical open-ended
    hierarchy on every code. Equality of functions is never assumed. *)
Definition level (ls : list nat) (tab : nat -> Rel) k : Rel :=
  fun A B => exists R, PCode ls tab k A R /\ PCode ls tab k B R /\
              R (point A) (point B) /\ tag ls A B.

Fixpoint table (ls : list nat) (k : nat) : nat -> Rel :=
  match k with
  | 0 => fun _ => full
  | S n => fun i => if i =? n then level ls (table ls n) n else table ls n i
  end.

Definition univ ls k := level ls (table ls k) k.
Definition code ls := PCode ls (univ ls).

Lemma table_lookup ls k i : i < k -> table ls k i = univ ls i.
Proof.
  induction k as [|k IH]; [lia|]. intros H.
  cbn [table]. destruct (Nat.eqb_spec i k) as [->|E].
  - reflexivity.
  - apply IH; lia.
Qed.

Lemma univ_iff ls k A B : univ ls k A B <->
  exists R, code ls k A R /\ code ls k B R /\
            R (point A) (point B) /\ tag ls A B.
Proof.
  split; intros [R [D [C H]]]; exists R; split.
  - eapply pc_local; [apply D|apply table_lookup].
  - split; [eapply pc_local; [apply C|apply table_lookup]|exact H].
  - eapply pc_local; [apply D|intros; symmetry; apply table_lookup; assumption].
  - split; [eapply pc_local; [apply C|intros; symmetry; apply table_lookup; assumption]|exact H].
Qed.

Section Universe.
Context {ls : list nat}.

Lemma same_code k A R l T : code ls k A R -> code ls l A T -> Ext R T.
Proof. intros K L. exact (proj2 (pc_unique K L)). Qed.

Lemma univ_sym k A B : univ ls k A B -> univ ls k B A.
Proof.
  rewrite !univ_iff. intros [R [D [C [H X]]]].
  exists R; split; [exact C|]. split; [exact D|]. split; [eapply per_sym; [exact (pc_per D)|exact H]|exact (tag_sym X)].
Qed.

Lemma univ_trans k A B C : univ ls k A B -> univ ls k B C -> univ ls k A C.
Proof.
  rewrite !univ_iff. intros [R [D [E [H X]]]] [T [F [L [K Y]]]].
  pose proof (same_code E F) as P.
  exists R; split; [exact D|]. split; [eapply pc_ext; [exact L|apply ext_sym; exact P]|].
  split; [eapply per_trans; [exact (pc_per D)|exact H|apply P; exact K]|eapply tag_trans; eauto].
Qed.

Lemma univ_wh k A A' B B' : Same ls A A' -> Same ls B B' ->
  univ ls k A B -> univ ls k A' B'.
Proof.
  rewrite !univ_iff. intros H K [R [D [C [W X]]]].
  exists R; split; [exact (pc_wh D H)|]. split; [exact (pc_wh C K)|].
  split.
  - eapply per_wh; [exact (pc_per D)|apply same_point; exact H|
                    apply same_point; exact K|exact W].
  - eapply tag_trans; [apply tag_sym; apply tag_wh; exact H|].
    eapply tag_trans; [apply X|apply tag_wh; apply K].
Qed.

Lemma univ_per k : PER ls (univ ls k).
Proof. constructor; eauto using univ_sym, univ_trans, univ_wh. Qed.

Lemma univ_left k A B : univ ls k A B -> univ ls k A A.
Proof. eauto using univ_trans, univ_sym. Qed.

Lemma univ_right k A B : univ ls k A B -> univ ls k B B.
Proof. eauto using univ_trans, univ_sym. Qed.

Lemma no_low_obs k A : k <= 1 -> Shape ls A k -> forall n, ~obs ls A n.
Proof.
  intros lo s n [pos [u [w <-]]].
  pose proof (shape_unique s (ex_intro _ _ (conj w (rank_sort ls u)))). lia.
Qed.

Lemma tag_low k A B : k <= 1 -> Shape ls A k -> Shape ls B k -> tag ls A B.
Proof.
  intros lo a b n. split; intro h; exfalso;
    [exact (no_low_obs lo a h)|exact (no_low_obs lo b h)].
Qed.

Lemma low_univ k A B : k <= 1 -> Shape ls A k -> Shape ls B k -> univ ls k A B.
Proof.
  intros lo a b. apply univ_iff.
  pose proof (tag_low lo a b) as t.
  destruct k as [|[|k]]; try lia.
  - exists full. split; [apply pc_zero_intro; [assumption|apply ext_refl]|].
    split; [apply pc_zero_intro; [assumption|apply ext_refl]|]. now split.
  - exists (small ls). split; [apply pc_one_intro; [assumption|apply ext_refl]|].
    split; [apply pc_one_intro; [assumption|apply ext_refl]|].
    split; [split; now apply low_point|assumption].
Qed.

Lemma univ_zero : Ext (univ ls 0) (small ls).
Proof.
  intros x y; split.
  - rewrite univ_iff. intros [R [a [b _]]]. exact (conj (pc_shape a) (pc_shape b)).
  - intros [a b]. apply low_univ; [lia|assumption|assumption].
Qed.

Lemma point_sort u : Wh ls (point (VSort u)) (HAtom (vlevel_eval ls u)).
Proof.
  pose proof (wh_point (wh_fill ls) (wh_sort ls u) (rank_sort ls u)) as w.
  unfold sample in w; destruct (vlevel_eval ls u); exact w.
Qed.

Lemma point_sorts u v : vlevel_eval ls u = vlevel_eval ls v ->
  univ ls (vlevel_eval ls u) (point (VSort u)) (point (VSort v)).
Proof.
  intros E. destruct (le_lt_dec (vlevel_eval ls u) 1) as [lo|hi].
  - apply low_univ; [exact lo| |rewrite E]; eexists;
      split; [apply point_sort|constructor|apply point_sort|constructor].
  - apply univ_iff. exists full.
    split; [eapply pc_atom; [apply point_sort|apply ext_refl|lia]|].
    split; [rewrite E; eapply pc_atom; [apply point_sort|apply ext_refl|lia]|].
    split; [exact I|]. intros n. split; intros [_ [w [W _]]];
      discriminate (wh_unique W (point_sort _)).
Qed.

Lemma sort_code u : code ls (S (vlevel_eval ls u)) (VSort u) (univ ls (vlevel_eval ls u)).
Proof.
  destruct (Nat.eq_dec (vlevel_eval ls u) 0) as [e|pos].
  - rewrite e. apply pc_one_intro; [rewrite <- e at 1; apply shape_sort|apply univ_zero].
  - eapply pc_sort; [constructor|apply ext_refl|apply univ_per|apply point_sorts; reflexivity|lia].
Qed.
Lemma sort_univ u v : vlevel_eval ls u = vlevel_eval ls v ->
  univ ls (S (vlevel_eval ls u)) (VSort u) (VSort v).
Proof.
  intros E. apply univ_iff. exists (univ ls (vlevel_eval ls u)).
  split; [apply sort_code|]. split; [rewrite E; apply sort_code|].
  split; [apply point_sorts|apply tag_sort]; exact E.
Qed.
(** [El] is selected canonically by intersection, so the family of
    relations at the fibers of a product needs no choice principle. *)
Definition El (ls : list nat) (A : VExpr) : Rel :=
  fun x y => forall k R, code ls k A R -> R x y.

Lemma el_ext k A R : code ls k A R -> Ext (El ls A) R.
Proof.
  intros D x y. split.
  - intros E. exact (E _ _ D).
  - intros H l T C. apply (same_code D C); exact H.
Qed.

Lemma el_code k A B : univ ls k A B -> code ls k A (El ls A).
Proof.
  rewrite univ_iff. intros [R [D _]].
  eapply pc_ext; [exact D|apply ext_sym; eauto using el_ext].
Qed.

Lemma el_per k A B : univ ls k A B -> PER ls (El ls A).
Proof. intros E. exact (pc_per (el_code E)). Qed.

Lemma el_eq k A B : univ ls k A B -> Ext (El ls A) (El ls B).
Proof.
  rewrite univ_iff. intros [R [D [C _]]].
  eapply ext_trans; [exact (el_ext D)|apply ext_sym; exact (el_ext C)].
Qed.

Lemma el_point k A B : univ ls k A B -> El ls A (point A) (point B).
Proof. rewrite univ_iff. intros [R [D [_ [H _]]]]. apply (el_ext D); assumption. Qed.

Lemma el_sort u : Ext (El ls (VSort u)) (univ ls (vlevel_eval ls u)).
Proof. eapply el_ext, sort_code. Qed.

Lemma el_zero A B : univ ls 0 A B -> Ext (El ls A) full.
Proof. intros E; apply (pc_zero (el_code E)). Qed.

End Universe.


Lemma el_one {ls A B} : univ ls 1 A B -> Ext (El ls A) (small ls).
Proof. intros E; apply (pc_one (el_code E)). Qed.

Definition Thin (R : Rel) := forall a b c d, R a b -> R c d -> R a d.

Lemma thin_pull R T : Ext R T -> Thin T -> Thin R.
Proof.
  intros X H a b c d ab cd. apply X.
  exact (H a b c d (proj1 (X _ _) ab) (proj1 (X _ _) cd)).
Qed.

(** The final thin layer contains sorts of levels at most one and
    products whose fibres are still thin. *)
Lemma thin_low {ls k A T} : code ls k A T -> k <= 2 -> Thin T.
Proof.
  unfold code. induction 1 as [A T z e|A T s e|A k T w e big|A u T w e p pt big|
    P A B i j R F T w a ia b ib e p pt big]; intro bound;
    eapply thin_pull; [exact e| |exact e| |exact e| |exact e| |exact e|].
  - unfold Thin, full; auto.
  - intros x y z t [l _] [_ r]; now split.
  - unfold Thin, full; auto.
  - intros x y z t xy zt. apply low_univ; [lia|exact (pc_shape (el_code xy))|
      exact (pc_shape (el_code (univ_sym zt)))].
  - intros f g p' q fg pq x y xy.
    exact (ib _ (per_left (pc_per a) xy) ltac:(lia) _ _ _ _ (fg x y xy) (pq x y xy)).
Qed.

Lemma el_mask {ls i A C x y} : univ ls i A C -> El ls A x y ->
    El ls A (mask i A x) (mask i C y).
Proof.
  intros D X. unfold mask. destruct (i <=? 1); [exact (el_point D)|exact X].
Qed.

Lemma el_mask_l {ls i A C x y} : univ ls i A C -> El ls A x y ->
    El ls A (mask i A x) y.
Proof.
  intros D X. unfold mask. destruct (Nat.leb_spec i 1); [|exact X].
  exact (thin_low (el_code D) ltac:(lia) (el_point D) X).
Qed.

Print Assumptions pc_shape.
Print Assumptions pc_unique.
Print Assumptions pc_local.
Print Assumptions univ_iff.
Print Assumptions univ_per.
Print Assumptions low_univ.
Print Assumptions sort_univ.
Print Assumptions el_code.
Print Assumptions thin_low.
Print Assumptions el_mask_l.
Print Assumptions el_mask.
