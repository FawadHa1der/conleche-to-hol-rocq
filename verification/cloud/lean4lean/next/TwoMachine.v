(** Rank-sensitive evaluation for a PER model. This is an auxiliary
    machine on realizers. It deliberately does not validate untyped beta.
    The application of a lambda whose annotation has rank zero or one
    uses the distinguished point of its domain. Only typed beta will
    have to agree with substitution in the source. *)
From Stdlib Require Export List Bool Arith PeanoNat Lia.
From LeanPort Require Export Syntax SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition point (A : VExpr) := VApp (VConst NameAnon []) A.
Definition mask i A x := if i <=? 1 then point A else x.

Inductive Head : Type :=
| HSort (u : VLevel)
| HPi (A B : VExpr)
| HLam (A b : VExpr)
| HFill
| HAtom (k : nat)
| HSection (B : VExpr).

(** At rank one every type has the same zero-ranked atom as a point.
    Higher products use the section taking x to the point of the fibre. *)
Definition sample ls h k :=
  match k with
  | 1 => HAtom 0
  | _ =>
    match h with
    | HSort u => HAtom (vlevel_eval ls u)
    | HPi _ B => HSection B
    | _ => HAtom 0
    end
  end.

Section Machine.
Variable ls : list nat.

Inductive Wh : VExpr -> Head -> Prop :=
| wh_sort u : Wh (VSort u) (HSort u)
| wh_pi A B : Wh (VForallE A B) (HPi A B)
| wh_lam A b : Wh (VLam A b) (HLam A b)
| wh_fill : Wh (VConst NameAnon []) HFill
| wh_beta f x A b h i z :
    Wh f (HLam A b) -> Wh A h -> Rank h i ->
    Wh (vinst0 b (mask i A x)) z -> Wh (VApp f x) z
| wh_point f A h k :
    Wh f HFill -> Wh A h -> Rank h k -> Wh (VApp f A) (sample ls h k)
| wh_elim f x B h :
    Wh f (HSection B) -> Wh (point (vinst0 B x)) h -> Wh (VApp f x) h
| wh_inert f x A B : Wh f (HPi A B) -> Wh (VApp f x) (HAtom 0)
| wh_blank f x : Wh f (HAtom 0) -> Wh (VApp f x) (HAtom 0)
with Rank : Head -> nat -> Prop :=
| rank_sort u : Rank (HSort u) (S (vlevel_eval ls u))
| rank_atom k : Rank (HAtom k) k
| rank_prop A B h : Wh (vinst0 B (point A)) h -> Rank h 0 -> Rank (HPi A B) 0
| rank_pi A B h g i j :
    Wh A h -> Rank h i -> Wh (vinst0 B (point A)) g -> Rank g (S j) ->
    Rank (HPi A B) (Nat.max i (S j))
| rank_lam A b h g i :
    Wh A h -> Rank h i -> i <= 1 -> Wh (vinst0 b (point A)) g -> Rank g 0 ->
    Rank (HLam A b) 0.

Scheme Wh_mut := Induction for Wh Sort Prop
  with Rank_mut := Induction for Rank Sort Prop.
Combined Scheme machine_mut from Wh_mut, Rank_mut.

Lemma unique_pair :
  (forall e h, Wh e h -> forall h', Wh e h' -> h = h') /\
  (forall h k, Rank h k -> forall j, Rank h j -> k = j).
Proof.
  apply machine_mut; intros;
    match goal with
    | w : Wh _ ?h |- _ = ?h => inversion w; subst
    | r : Rank _ ?k |- _ = ?k => inversion r; subst
    end; try reflexivity;
    repeat match goal with
    | ih : forall h', Wh ?x h' -> ?h = h', w : Wh ?x ?g |- _ =>
        tryif constr_eq h g then fail 0 else
          let e := fresh in pose proof (ih _ w) as e; clear ih; inversion e; subst; try clear e
    | ih : forall k, Rank ?x k -> ?i = k, w : Rank ?x ?j |- _ =>
        tryif constr_eq i j then fail 0 else
          let e := fresh in pose proof (ih _ w) as e; clear ih; inversion e; subst; try clear e
    end; try reflexivity; eauto.
Qed.

Lemma wh_unique e h h' : Wh e h -> Wh e h' -> h = h'.
Proof. intros w w2. exact (proj1 unique_pair _ _ w _ w2). Qed.

Definition Shape e k := exists h, Wh e h /\ Rank h k.

Lemma shape_unique e i j : Shape e i -> Shape e j -> i = j.
Proof.
  intros [h [w r]] [g [u t]]. rewrite (wh_unique w u) in r.
  exact (proj2 unique_pair _ _ r _ t).
Qed.

Lemma shape_sort u : Shape (VSort u) (S (vlevel_eval ls u)).
Proof. exists (HSort u). split; constructor. Qed.

Definition low e := Shape e 0.
Lemma low_app f : low f -> forall x, low (VApp f x).
Proof.
  intros [h [w r]] x. inversion r; subst; try lia.
  - exists (HAtom 0). split; [apply wh_blank|constructor]. assumption.
  - exists (HAtom 0). split; [eapply wh_inert; exact w|constructor].
  - match goal with
    | hb : Wh (vinst0 ?b (point ?a)) ?g, le : ?i <= 1 |- _ =>
      exists g; split; [eapply wh_beta; [exact w|eassumption|eassumption|];
        unfold mask; rewrite (proj2 (Nat.leb_le _ _) le); exact hb|assumption]
    end.
Qed.

Lemma low_lam A i b :
  Shape A i -> i <= 1 -> low (vinst0 b (point A)) -> low (VLam A b).
Proof.
  intros [h [w r]] le [g [u s]]. exists (HLam A b).
  split; [constructor|eapply rank_lam; eassumption].
Qed.

Definition Same (a b : VExpr) := forall h, Wh a h <-> Wh b h.
Lemma same_refl a : Same a a.
Proof. intros h; reflexivity. Qed.
Lemma same_sym a b : Same a b -> Same b a.
Proof. intros e h. symmetry. apply e. Qed.
Lemma same_fwd a b h : Same a b -> Wh a h -> Wh b h.
Proof. intros e. apply e. Qed.
Lemma same_bwd a b h : Same a b -> Wh b h -> Wh a h.
Proof. intros e. apply e. Qed.
Lemma same_shape a b k : Same a b -> Shape a k -> Shape b k.
Proof. intros e [h [w r]]. exists h. split; [now apply e|exact r]. Qed.

Lemma same_app f f' x : Same f f' -> Same (VApp f x) (VApp f' x).
Proof.
  intros e h. split; intro w; inversion w; subst; eauto using Wh, same_fwd, same_bwd.
Qed.

Lemma same_point a b : Same a b -> Same (point a) (point b).
Proof.
  intro e. unfold point. intros h. split; intro w; inversion w; subst;
    repeat match goal with u : Wh (VConst NameAnon []) _ |- _ => inversion u; subst; clear u end;
    eauto using Wh, same_fwd, same_bwd.
Qed.

Lemma same_beta A i : Shape A i -> forall b x,
  Same (VApp (VLam A b) x) (vinst0 b (mask i A x)).
Proof.
  intros s b x h. split.
  - intro w. inversion w; subst; match goal with
    | f : Wh (VLam _ _) _ |- _ => inversion f; subst
    end.
    match goal with u : Wh ?dom ?g, r : Rank ?g _ |- _ =>
      rewrite (shape_unique s (ex_intro _ g (conj u r))); assumption end.
  - destruct s as [g [w r]]. intro p. eapply wh_beta; [constructor|exact w|exact r|exact p].
Qed.

Lemma same_point_pi P A B i x :
  Wh P (HPi A B) -> Shape P i -> 2 <= i ->
  Same (VApp (point P) x) (point (vinst0 B x)).
Proof.
  intros w [g [u r]] hi. rewrite (wh_unique u w) in r.
  assert (p : Wh (point P) (HSection B)).
  { destruct i as [|[|i]]; try lia. exact (wh_point (wh_fill) w r). }
  intro h. split; [|intro q; exact (wh_elim p q)].
  intro e. inversion e; subst; match goal with
    | a : Wh (point P) _ |- _ =>
      tryif constr_eq a p then fail 0 else
        let k := fresh in pose proof (wh_unique p a) as k; inversion k; subst; assumption
  end.
Qed.
End Machine.

Definition obs ls t n := 0 < n /\ exists u, Wh ls t (HSort u) /\ vlevel_eval ls u = n.
Definition tag ls A B := forall n, obs ls A n <-> obs ls B n.

Lemma tag_wh ls A B : Same ls A B -> tag ls A B.
Proof. intros e n. unfold obs. split; intros [p [u [w r]]]; split; try assumption;
  exists u; split; [apply e| |apply e|]; assumption. Qed.
Lemma tag_sym ls A B : tag ls A B -> tag ls B A.
Proof. intros e n; symmetry; apply e. Qed.
Lemma tag_trans ls A B C : tag ls A B -> tag ls B C -> tag ls A C.
Proof. intros e d n; transitivity (obs ls B n); auto. Qed.
Lemma tag_pi ls A B C D : tag ls (VForallE A B) (VForallE C D).
Proof. intros n. split; intros [_ [u [w _]]]; inversion w. Qed.
Lemma tag_sort ls u v : vlevel_eval ls u = vlevel_eval ls v ->
  tag ls (VSort u) (VSort v).
Proof.
  intros e n. split; intros [p [l [w a]]]; inversion w; subst; split; try assumption.
  - exists v. split; [constructor|congruence].
  - exists u. split; [constructor|congruence].
Qed.
Lemma tag_no_confusion ls u A B :
  0 < vlevel_eval ls u -> ~ tag ls (VSort u) (VForallE A B).
Proof.
  intros p e. destruct (proj1 (e _) (conj p (ex_intro _ u (conj (wh_sort ls _) eq_refl))))
    as [_ [v [w _]]]. inversion w.
Qed.

Print Assumptions unique_pair.
Print Assumptions shape_unique.
Print Assumptions low_app.
Print Assumptions low_lam.
Print Assumptions same_beta.
Print Assumptions same_point_pi.
Print Assumptions tag_no_confusion.
