(** A second, syntactically constrained PER construction. All terms
    tested by a function must be equal in the fixed target context.
    Reflection of stuck terms replaces the old context-filling operator.
    Empty domains are harmless: the level of a codomain is determined
    in the extended target context, without selecting any inhabitant. *)
From Cancel Require Export Site.
Set Implicit Arguments.
Unset Strict Implicit.

(** Reflection is only required for an open target. With no variables,
    the identity substitution is valid without any neutral inhabitants.
    This distinction forces a real constructor at every closed B. *)
Definition OpenSite W := target W <> nil.
Definition reflects W (R : Rel) := OpenSite W -> forall x y, Headless x -> Headless y -> R x y.

Definition tested W A (R : Rel) : Rel := fun x y => R x y /\ eqw W x y A.

Lemma test_left W A R x y : PER R -> tested W A R x y -> tested W A R x x.
Proof. intros P [H K]; split; [exact (per_left P H)|exact (VIsDefEq_refl_l K)]. Qed.

Lemma test_right W A R x y : PER R -> tested W A R x y -> tested W A R y y.
Proof. intros P [H K]; split; [exact (per_right P H)|exact (VIsDefEq_refl_r K)]. Qed.

Lemma test_flip W A R x y : PER R -> tested W A R x y -> tested W A R y x.
Proof.
  intros P [H K]; split; [eapply per_sym; eauto|exact (VDF_symm K)].
Qed.

Lemma test_ext W A C R T : sw W A C -> Ext R T -> Ext (tested W A R) (tested W C T).
Proof. intros H L x y. unfold tested. rewrite (sw_convert x y H), (L x y). reflexivity. Qed.

Definition tested_arrow W A R F := arrows (tested W A R) F.

Lemma tested_arrow_ext W A C R T F G : PER R -> Ext (tested W A R) (tested W C T) ->
  (forall x, tested W A R x x -> Ext (F x) (G x)) ->
  Ext (tested_arrow W A R F) (tested_arrow W C T G).
Proof.
  intros P E H. intros f g; split; intros K x y Y.
  - apply E in Y. apply H; [exact (test_left P Y)|apply K; exact Y].
  - apply H; [exact (test_left P Y)|apply K; apply E; exact Y].
Qed.

(** Only change an endpoint when both its computation and its type
    justify the change. This keeps the witness for a dependent eliminator. *)
Definition Stable W A (R : Rel) := forall x x' y,
  Same x x' -> eqw W x x' A -> R x y -> R x' y.

Lemma stable_ext W A R T : Ext R T -> Stable W A R -> Stable W A T.
Proof. intros E H x x' y X K L. apply E. eapply H; [exact X|exact K|apply E; exact L]. Qed.

Lemma stable_conv W A A' R : sw W A A' -> Stable W A R -> Stable W A' R.
Proof. intros E H x x' y X K. apply H; [exact X|apply (sw_convert x x' E); exact K]. Qed.

Definition exposes W x p := Wh x (HTag p) /\ eqw W x (VApp C p) B.
Definition Box W (R : Rel) : Rel := fun x y =>
  (OpenSite W /\ Headless x /\ Headless y) \/
  exists p q, exposes W x p /\ exposes W y q /\ tested W prop R p q.

Inductive GCode (W : Site) (tab : nat -> Rel) :
    nat -> VExpr -> Rel -> Prop :=
| gc_stuck A k T :
    Headless A -> OpenSite W -> Ext T full -> GCode W tab k A T
| gc_sort A u T :
    Wh A (HSort u) -> Ext T (tab (evaluates W u)) ->
    PER T -> reflects W T -> Stable W A T ->
    GCode W tab (S (evaluates W u)) A T
| gc_prop P A B T :
    Wh P (HPi A B) -> supp W A B 0 -> Ext T full ->
    GCode W tab 0 P T
| gc_pi P A B i j R F T :
    Wh P (HPi A B) -> supp W A B (S j) -> GCode W tab i A R ->
    (forall x, tested W A R x x -> GCode W tab (S j) (vinst0 B x) (F x)) ->
    Ext T (tested_arrow W A R F) ->
    PER T -> reflects W T -> Stable W P T ->
    GCode W tab (Nat.max i (S j)) P T
| gc_box A T :
    Wh A HB -> Ext T (Box W (tab 0)) ->
    PER T -> reflects W T -> Stable W A T ->
    GCode W tab 1 A T.

Section Basic.
Context {W : Site} {tab : nat -> Rel}.

Lemma gc_per k A R : GCode W tab k A R -> PER R.
Proof.
  intros E; destruct E; eauto using per_ext, per_full, ext_sym.
Qed.

Lemma gc_neutral k A R : GCode W tab k A R -> reflects W R.
Proof.
  intros E; destruct E; try assumption; intros _ x y X Y;
    match goal with H : Ext _ full |- _ => apply H; exact I end.
Qed.

Lemma gc_stable k A R : GCode W tab k A R -> Stable W A R.
Proof.
  intros E; destruct E; try assumption;
    intros x x' y U V _; match goal with H : Ext _ full |- _ => apply H; exact I end.
Qed.

Lemma gc_wh k A B R : GCode W tab k A R -> Same A B -> sw W A B -> GCode W tab k B R.
Proof.
  intros E; destruct E; intros X K.
  - apply gc_stuck; [apply (headless_wh X)| |]; assumption.
  - eapply gc_sort; [eauto using same_fwd|assumption|assumption|assumption|eauto using stable_conv].
  - eapply gc_prop; eauto using same_fwd.
  - eapply gc_pi; [eapply same_fwd; eassumption|eassumption|eassumption
    |eassumption|eassumption|eassumption|eassumption|eauto using stable_conv].
  - eapply gc_box; [eauto using same_fwd|assumption|assumption|assumption|eauto using stable_conv].
Qed.

Lemma gc_ext k A R T : GCode W tab k A R -> Ext R T -> GCode W tab k A T.
Proof.
  intros E; destruct E; intros X.
  - eapply gc_stuck; eauto using ext_sym, ext_trans.
  - eapply gc_sort; eauto using ext_sym, ext_trans, per_ext, stable_ext.
    intros K x y U V; apply X; auto.
  - eapply gc_prop; eauto using ext_sym, ext_trans.
  - eapply gc_pi; [eassumption|eassumption|eassumption|eassumption
    |eauto using ext_trans, ext_sym|eauto using per_ext| |eauto using stable_ext].
    intros K x y U V; apply X; auto.
  - eapply gc_box; eauto using ext_sym, ext_trans, per_ext, stable_ext.
    intros K x y U V; apply X; auto.
Qed.

Lemma gc_zero A R : GCode W tab 0 A R -> Ext R full.
Proof.
  intros E. inversion E; subst; auto. lia.
Qed.

Lemma gc_unique k A R : GCode W tab k A R ->
  forall l T, GCode W tab l A T -> Ext R T.
Proof.
  intros E. induction E as [A k T W0 O X|A u T W0 X P D S0|
    A A0 B T W0 C X|A A0 B i j R F T W0 Z D ID C IC X P H S0|A T W0 X P D S0].
  all: intros l T' E; inversion E; subst;
    try match goal with
    | N : Headless ?a, V : Wh ?a _ |- _ => contradiction (N _ V)
    end; try match goal with
    | W' : Wh ?a ?h' |- _ =>
      let K := fresh in pose proof (wh_unique W0 W') as K;
      inversion K; subst; clear K
    end.
  all: try solve [eauto using ext_sym, ext_trans].
  all: try match goal with
    | Z : supp ?w ?a ?b 0, Q : supp ?w ?a ?b (S _) |- _ =>
      discriminate (supp_unique Z Q)
    end.
  pose proof (ID _ _ H2) as XR.
  assert (XT : Ext (tested W A1 R) (tested W A1 R0)).
  { intros x y. unfold tested. rewrite (XR x y); reflexivity. }
  eapply ext_trans; [exact X|]. eapply ext_trans; [|exact (ext_sym H4)].
  apply tested_arrow_ext; [exact (gc_per D)|exact XT|].
  intros x Rx. exact (IC _ Rx _ _ (H3 _ (proj1 (XT x x) Rx))).
Qed.

Lemma gc_local k A R : GCode W tab k A R ->
  forall tab', (forall i, i < k -> tab i = tab' i) -> GCode W tab' k A R.
Proof.
  intros E. induction E; intros t L.
  - eapply gc_stuck; eauto.
  - eapply gc_sort; [exact H|rewrite <- L; [exact H0|lia]|assumption|assumption|assumption].
  - eapply gc_prop; eauto.
  - eapply gc_pi; [eassumption|eassumption|apply IHE; intros; apply L; lia|
      intros; apply H2; [assumption|intros; apply L; lia]|
      eassumption|eassumption|eassumption|eassumption].
  - eapply gc_box; [exact H|rewrite <- L; [exact H0|lia]|assumption|assumption|assumption].
Qed.

End Basic.

(** The finite tower at depth k answers requests strictly below k.
    Locality then identifies the answer with the canonical open-ended
    hierarchy on every code. Equality of functions is never assumed. *)
Definition layer (W : Site) (tab : nat -> Rel) k : Rel :=
  fun A B => exists R, GCode W tab k A R /\ GCode W tab k B R /\
              tracks W A B.

Fixpoint tower (W : Site) (k : nat) : nat -> Rel :=
  match k with
  | 0 => fun _ => full
  | S n => fun i => if i =? n then layer W (tower W n) n else tower W n i
  end.

Definition sortG W k := layer W (tower W k) k.
Definition decodeG W := GCode W (sortG W).

Lemma tower_lookup W k i : i < k -> tower W k i = sortG W i.
Proof.
  induction k as [|k IH]; [lia|]. intros H.
  cbn [tower]. destruct (Nat.eqb_spec i k) as [->|E].
  - reflexivity.
  - apply IH; lia.
Qed.

Lemma sortG_iff W k A B : sortG W k A B <->
  exists R, decodeG W k A R /\ decodeG W k B R /\
            tracks W A B.
Proof.
  split; intros [R [D [C H]]]; exists R; split.
  - eapply gc_local; [apply D|apply tower_lookup].
  - split; [eapply gc_local; [apply C|apply tower_lookup]|exact H].
  - eapply gc_local; [apply D|intros; symmetry; apply tower_lookup; assumption].
  - split; [eapply gc_local; [apply C|intros; symmetry; apply tower_lookup; assumption]|exact H].
Qed.

Section Universe.
Context {W : Site}.


Lemma sortG_sym k A B : sortG W k A B -> sortG W k B A.
Proof.
  rewrite !sortG_iff. intros [R [D [C H]]].
  exists R; split; [exact C|split; [exact D|exact (tracks_sym H)]].
Qed.

Lemma sortG_trans k A B C : sortG W k A B -> sortG W k B C -> sortG W k A C.
Proof.
  rewrite !sortG_iff. intros [R [D [E H]]] [T [F [L K]]].
  exists R; split; [exact D|]. split; [exact (gc_ext L (gc_unique F E))|].
  exact (tracks_trans H K).
Qed.

Lemma sortG_stable u : Stable W (VSort u) (sortG W (evaluates W u)).
Proof.
  intros x x' y H K. rewrite !sortG_iff. intros [R [D [C X]]].
  exists R. split; [exact (gc_wh D H (ex_intro _ u K))|].
  split; [exact C|exact (tracks_wh H (same_refl _) X)].
Qed.

Lemma sortG_per k : PER (sortG W k).
Proof. constructor; eauto using sortG_sym, sortG_trans. Qed.

Lemma sortG_left k A B : sortG W k A B -> sortG W k A A.
Proof. eauto using sortG_trans, sortG_sym. Qed.

Lemma sortG_right k A B : sortG W k A B -> sortG W k B B.
Proof. eauto using sortG_trans, sortG_sym. Qed.

Lemma sortG_reflects k : reflects W (sortG W k).
Proof.
  intros O A B H K. apply sortG_iff. exists full.
  split; [apply gc_stuck; [exact H|exact O|apply ext_refl]|].
  split; [apply gc_stuck; [exact K|exact O|apply ext_refl]|apply tracks_headless; assumption].
Qed.

Lemma sortG_code u :
  decodeG W (S (evaluates W u)) (VSort u) (sortG W (evaluates W u)).
Proof.
  eapply gc_sort; [constructor|apply ext_refl|apply sortG_per|apply sortG_reflects|apply sortG_stable].
Qed.

Lemma sortG_intro u v : evaluates W u = evaluates W v ->
  sortG W (S (evaluates W u)) (VSort u) (VSort v).
Proof.
  intros E. apply sortG_iff. exists (sortG W (evaluates W u)).
  split; [apply sortG_code|]. split; [rewrite E; apply sortG_code|].
  apply tracks_sort; exact E.
Qed.

Definition Mem (W : Site) (A : VExpr) : Rel :=
  fun x y => forall k R, decodeG W k A R -> R x y.

Lemma mem_ext k A R : decodeG W k A R -> Ext (Mem W A) R.
Proof.
  intros D x y. split.
  - intros E. exact (E _ _ D).
  - intros H l T C. apply (gc_unique D C); exact H.
Qed.

Lemma mem_code k A B : sortG W k A B -> decodeG W k A (Mem W A).
Proof.
  rewrite sortG_iff. intros [R [D _]].
  exact (gc_ext D (ext_sym (mem_ext D))).
Qed.

Lemma mem_per k A B : sortG W k A B -> PER (Mem W A).
Proof. intros E. exact (gc_per (mem_code E)). Qed.

Lemma mem_eq k A B : sortG W k A B -> Ext (Mem W A) (Mem W B).
Proof.
  rewrite sortG_iff. intros [R [D [C _]]].
  eapply ext_trans; [exact (mem_ext D)|apply ext_sym; exact (mem_ext C)].
Qed.

Lemma mem_sort u : Ext (Mem W (VSort u)) (sortG W (evaluates W u)).
Proof. eapply mem_ext, sortG_code. Qed.

Lemma mem_zero A B : sortG W 0 A B -> Ext (Mem W A) full.
Proof. intros E; apply (gc_zero (mem_code E)). Qed.

Lemma mem_neutral A : reflects W (Mem W A).
Proof. intros O x y H K k R D. exact (gc_neutral D O H K). Qed.

Lemma mem_stable A : Stable W A (Mem W A).
Proof. intros x x' y U V H k R D. exact (gc_stable D U V (H _ _ D)). Qed.

End Universe.
Arguments mem_stable {W A x x' y} _ _ _.

Print Assumptions test_left.
Print Assumptions test_right.
Print Assumptions test_flip.
Print Assumptions test_ext.
Print Assumptions tested_arrow_ext.
Print Assumptions stable_ext.
Print Assumptions stable_conv.
Print Assumptions gc_per.
Print Assumptions gc_neutral.
Print Assumptions gc_stable.
Print Assumptions gc_wh.
Print Assumptions gc_ext.
Print Assumptions gc_zero.
Print Assumptions gc_unique.
Print Assumptions gc_local.
Print Assumptions tower_lookup.
Print Assumptions sortG_iff.
Print Assumptions sortG_sym.
Print Assumptions sortG_trans.
Print Assumptions sortG_stable.
Print Assumptions sortG_per.
Print Assumptions sortG_left.
Print Assumptions sortG_right.
Print Assumptions sortG_reflects.
Print Assumptions sortG_code.
Print Assumptions sortG_intro.
Print Assumptions mem_ext.
Print Assumptions mem_code.
Print Assumptions mem_per.
Print Assumptions mem_eq.
Print Assumptions mem_sort.
Print Assumptions mem_zero.
Print Assumptions mem_neutral.
Print Assumptions mem_stable.
