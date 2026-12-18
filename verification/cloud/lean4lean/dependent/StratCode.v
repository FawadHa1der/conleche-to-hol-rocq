(** Refinement of SepCode for positive terms. A positive-rank atom
    now admits only elements computing to a canonical opaque point.
    Rank-zero atoms remain indiscrete, so proof irrelevance is intact. *)
From Joint Require Export NestPoint.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Rel := VExpr -> VExpr -> Prop.
Definition Ext (R T : Rel) : Prop := forall x y, R x y <-> T x y.
Definition full : Rel := fun _ _ => True.

Record PER (R : Rel) : Prop := {
  per_sym : forall x y, R x y -> R y x;
  per_trans : forall x y z, R x y -> R y z -> R x z;
  per_wh : forall x x' y y', Same x x' -> Same y y' -> R x y -> R x' y'
}.

Lemma per_left (R : Rel) x y : PER R -> R x y -> R x x.
Proof. intros P H. eapply per_trans; [apply P|apply H|eapply per_sym; eauto]. Qed.

Lemma per_right (R : Rel) x y : PER R -> R x y -> R y y.
Proof. intros P H. eapply per_left; [apply P|eapply per_sym; eauto]. Qed.

Lemma ext_refl R : Ext R R.
Proof. intros x y; reflexivity. Qed.

Lemma ext_sym R T : Ext R T -> Ext T R.
Proof. intros E x y; symmetry; apply E. Qed.

Lemma ext_trans R T V : Ext R T -> Ext T V -> Ext R V.
Proof. intros E F x y; transitivity (T x y); auto. Qed.

Lemma per_ext R T : PER R -> Ext R T -> PER T.
Proof.
  intros P E. constructor.
  - intros x y H; apply E. eapply per_sym; [apply P|apply E; exact H].
  - intros x y z H K; apply E. eapply per_trans with (y:=y);
      [apply P|apply E; exact H|apply E; exact K].
  - intros x x' y y' X Y H; apply E. eapply per_wh;
      [apply P|apply X|apply Y|apply E; exact H].
Qed.

Lemma per_full : PER full.
Proof. constructor; unfold full; auto. Qed.

Definition atom_fibre (k : nat) : Rel :=
  fun x y => k <> 0 -> Wh x HAtomPoint /\ Wh y HAtomPoint.

Lemma atom_per k : PER (atom_fibre k).
Proof.
  constructor.
  - intros x y h pos. exact (conj (proj2 (h pos)) (proj1 (h pos))).
  - intros x y z h h' pos. exact (conj (proj1 (h pos)) (proj2 (h' pos))).
  - intros x x' y y' ex ey h pos.
    exact (conj (same_fwd ex (proj1 (h pos))) (same_fwd ey (proj2 (h pos)))).
Qed.

Lemma atom_point A u : Wh A (HAtom u) -> Wh (point A) HAtomPoint.
Proof. intros h. unfold point. eapply wh_atom_point; [constructor|exact h]. Qed.

Lemma atom_full : Ext (atom_fibre 0) full.
Proof. intros x y; unfold atom_fibre, full; tauto. Qed.

Definition arrows (R : Rel) (F : VExpr -> Rel) : Rel :=
  fun f g => forall x y, R x y -> F x (VApp f x) (VApp g y).

Lemma arrows_ext R T F G : PER R -> Ext R T ->
  (forall x, R x x -> Ext (F x) (G x)) ->
  Ext (arrows R F) (arrows T G).
Proof.
  intros P E H. intros f g; split; intros K x y A.
  - apply E in A. apply H; [eapply per_left; eauto|apply K; exact A].
  - apply H; [eapply per_left; eauto|apply K; apply E; exact A].
Qed.

(** The table parameter represents the lower universes. The impredicative
    case never descends into the domain. Its one codomain sample suffices
    to separate it from every computational product code, since those
    codes must contain [point A] in their domains. *)
Inductive PCode (ls : list nat) (tab : nat -> Rel) :
    nat -> VExpr -> Rel -> Prop :=
| pc_atom A u T :
    Wh A (HAtom u) -> Ext T (atom_fibre (vlevel_eval ls u)) ->
    PCode ls tab (vlevel_eval ls u) A T
| pc_sort A u T :
    Wh A (HSort u) -> Ext T (tab (vlevel_eval ls u)) ->
    PER T -> T (point A) (point A) ->
    PCode ls tab (S (vlevel_eval ls u)) A T
| pc_prop P A B T :
    Wh P (HPi A B) -> PCode ls tab 0 (vinst0 B (point A)) full ->
    Ext T full ->
    PCode ls tab 0 P T
| pc_pi P A B i j R F T :
    Wh P (HPi A B) -> PCode ls tab i A R ->
    (forall x, R x x -> PCode ls tab (S j) (vinst0 B x) (F x)) ->
    Ext T (arrows R F) ->
    PER T -> T (point P) (point P) ->
    PCode ls tab (Nat.max i (S j)) P T.

Section Basic.
Context {ls : list nat} {tab : nat -> Rel}.

Lemma pc_per k A R : PCode ls tab k A R -> PER R.
Proof.
  intros E; destruct E; eauto using per_ext, per_full, ext_sym, atom_per.
Qed.

Lemma pc_point k A R : PCode ls tab k A R -> R (point A) (point A).
Proof.
  intros E; destruct E; try assumption.
  - apply H0. intro. split; exact (atom_point H).
  - match goal with H : Ext _ full |- _ => apply H; exact I end.
Qed.

Lemma pc_wh k A B R : PCode ls tab k A R -> Same A B -> PCode ls tab k B R.
Proof.
  intros E; destruct E; intros S0.
  - eapply pc_atom; eauto using same_fwd.
  - eapply pc_sort; [eauto using same_fwd|assumption|assumption|eapply per_wh; eauto using same_point].
  - eapply pc_prop; eauto using same_fwd.
  - eapply pc_pi; [eapply same_fwd; eassumption|eassumption|eassumption
    |eassumption|eassumption|eapply per_wh; eauto using same_point].
Qed.

Lemma pc_ext k A R T : PCode ls tab k A R -> Ext R T -> PCode ls tab k A T.
Proof.
  intros E; destruct E; intros X.
  - eapply pc_atom; eauto using ext_sym, ext_trans.
  - eapply pc_sort; eauto using ext_sym, ext_trans, per_ext. apply X; assumption.
  - eapply pc_prop; eauto using ext_sym, ext_trans.
  - eapply pc_pi; [eassumption|eassumption|eassumption
    |eauto using ext_trans, ext_sym|eauto using per_ext|apply X; assumption].
Qed.

Lemma pc_zero A R : PCode ls tab 0 A R -> Ext R full.
Proof.
  intros E. inversion E; subst; auto.
  - match goal with
    | X : Ext _ (atom_fibre ?k), K : ?k = 0 |- _ =>
        rewrite K in X; exact (ext_trans X atom_full)
    end.
  - lia.
Qed.

Lemma pc_unique k A R : PCode ls tab k A R ->
  forall l T, PCode ls tab l A T -> k = l /\ Ext R T.
Proof.
  intros E. induction E as [A u T W X|A u T W X P D|
    A A0 B T W C IH X|A A0 B i j R F T W D ID C IC X P H].
  all: intros l T' E; inversion E; subst;
    match goal with
    | W' : Wh ?a ?h' |- _ =>
      let K := fresh in pose proof (wh_unique W W') as K;
      inversion K; subst; clear K
    end.
  all: try solve [split; [reflexivity | eauto using ext_sym, ext_trans]].
  - destruct (IH _ _ (H1 _ (pc_point H0))) as [K _]; discriminate.
  - match goal with
    | K : PCode _ _ 0 _ full |- _ =>
      destruct (IC _ (pc_point D) _ _ K) as [Hk _]; discriminate end.
  - destruct (ID _ _ H1) as [-> XR].
    destruct (IC _ (pc_point D) _ _ (H2 _ (pc_point H1))) as [Y _].
    split; [rewrite Y; reflexivity|].
    eapply ext_trans; [apply X|]. eapply ext_trans; [|apply ext_sym; apply H3].
    apply arrows_ext; [exact (pc_per D)|exact XR|].
    intros x Rx. apply (proj2 (IC _ Rx _ _ (H2 _ (proj1 (XR x x) Rx)))).
Qed.

Lemma pc_local k A R : PCode ls tab k A R ->
  forall tab', (forall i, i < k -> tab i = tab' i) -> PCode ls tab' k A R.
Proof.
  intros E. induction E; intros t L.
  - eapply pc_atom; eauto.
  - eapply pc_sort; [exact H|rewrite <- L; [exact H0|lia]|assumption|assumption].
  - eapply pc_prop; eauto.
  - eapply pc_pi; [eassumption|apply IHE; intros; apply L; lia|
      intros; apply H1; [assumption|intros; apply L; lia]|
      eassumption|eassumption|eassumption].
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
  exists R; split; [exact C|]. split; [exact D|]. split.
  - eapply per_sym; [exact (pc_per D)|exact H].
  - exact (tag_sym X).
Qed.

Lemma univ_trans k A B C : univ ls k A B -> univ ls k B C -> univ ls k A C.
Proof.
  rewrite !univ_iff. intros [R [D [E [H X]]]] [T [F [L [K Y]]]].
  pose proof (same_code E F) as P.
  exists R; split; [exact D|]. split; [eapply pc_ext; [exact L|apply ext_sym; exact P]|].
  split; [eapply per_trans; [exact (pc_per D)|exact H|apply P; exact K]|eapply tag_trans; eauto].
Qed.

Lemma univ_wh k A A' B B' : Same A A' -> Same B B' ->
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

Lemma univ_per k : PER (univ ls k).
Proof. constructor; eauto using univ_sym, univ_trans, univ_wh. Qed.

Lemma univ_left k A B : univ ls k A B -> univ ls k A A.
Proof. eauto using univ_trans, univ_sym. Qed.

Lemma univ_right k A B : univ ls k A B -> univ ls k B B.
Proof. eauto using univ_trans, univ_sym. Qed.

Lemma point_sorts u v : vlevel_eval ls u = vlevel_eval ls v ->
  univ ls (vlevel_eval ls u) (point (VSort u)) (point (VSort v)).
Proof.
  intros E. apply univ_iff. exists (atom_fibre (vlevel_eval ls u)). unfold point.
  assert (D : forall w, Wh (VApp (VConst NameAnon []) (VSort w)) (HAtom w))
      by (intros; eauto using Wh).
  split; [eapply pc_atom; [apply D|apply ext_refl]|].
  split; [rewrite E; eapply pc_atom; [apply D|apply ext_refl]|].
  split.
  - intros _. split; [exact (atom_point (D u)) |exact (atom_point (D v))].
  - exact (tag_atoms (D _) (D _)).
Qed.

Lemma sort_code u : code ls (S (vlevel_eval ls u)) (VSort u) (univ ls (vlevel_eval ls u)).
Proof.
  eapply pc_sort; [constructor|apply ext_refl|apply univ_per|apply point_sorts; reflexivity].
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

Lemma el_per k A B : univ ls k A B -> PER (El ls A).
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

Print Assumptions pc_unique.
Print Assumptions univ_iff.
Print Assumptions univ_per.
Print Assumptions el_sort.
Print Assumptions el_zero.
