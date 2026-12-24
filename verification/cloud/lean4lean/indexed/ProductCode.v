(** Reading dependent product trees through finite graph tests.
    Only the endpoints are restricted. A reference is allowed if the
    binder ranges over a sort whose numerical level is always >= 1. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import ConstantGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition large ls A : Prop :=
  match A with VSort u => 1 <= vlevel_eval ls u | _ => False end.
Lemma choose ls A : large ls A \/ ~ large ls A.
Proof. destruct A;cbn;try tauto;lia. Qed.

Definition ref (G:list VExpr) i :=
  exists A, nth_error G i = Some A /\ forall ls, large ls A.
Inductive tree (G:list VExpr) : VExpr -> Prop :=
| var i : ref G i -> tree G (VBVar i)
| sort u : tree G (VSort u)
| prod A B : tree G A -> tree (A::G) B -> tree G (VForallE A B).

Inductive same : VExpr -> VExpr -> Prop :=
| variable i : same (VBVar i) (VBVar i)
| universe u v : vlevel_equiv u v -> same (VSort u) (VSort v)
| arrow A B A' B' : same A A' -> same B B' -> same (VForallE A B) (VForallE A' B').

Definition live G (s:Assignment) := forall i, ref G i -> D (s i) (ty atom).
Definition colored G (s:Assignment) (f:nat -> bool) :=
  live G s /\ forall i, ref G i -> (D (s i) atom <-> f i = true).
Definition paint (b:bool) := if b then [ty (ty atom);ty atom] else [ty (ty atom)].

Lemma up_live G A s x ls :
  live G s -> (large ls A -> D x (ty atom)) -> live (A::G) (push s x).
Proof.
  intros p q [|i] [B [h r]].
  - injection h as <-. apply q,r.
  - apply (p i). now exists B.
Qed.

Lemma up_colored G A s x ls f :
  colored G s (fun i => f (S i)) ->
  (large ls A -> D x (ty atom) /\ (D x atom <-> f 0 = true)) ->
  colored (A::G) (push s x) f.
Proof.
  intros [p q] c. split.
  - apply (@up_live G A s x ls p). intro t. exact (proj1 (c t)).
  - intros [|i] [B [h r]].
    + injection h as <-. exact (proj2 (c (r ls))).
    + apply (q i). now exists B.
Qed.

Lemma high k b : 2 <= k -> finite_in (paint b) (D (U 0 k)).
Proof.
  intro h. destruct k as [|[|k]];[lia|lia|].
  intros t m. right. split;[lia|]. rewrite Nat.sub_0_r.
  destruct b;cbn [paint In] in m; intuition subst;repeat constructor.
Qed.

Lemma color A b : finite_in (paint b) (D A) ->
  D (C A (paint b)) (ty atom) /\ (D (C A (paint b)) atom <-> b = true).
Proof.
  intros h. split.
  - split;[apply h|exists (ty (ty atom));split;[|constructor]];destruct b;now left.
  - destruct b.
    + split;[reflexivity|]. intros _. split;[apply h;right;now left|].
      exists (ty atom). split;[right;now left|constructor].
    + intros. split;[|discriminate]. intros [_ [t [[<-|[]] bad]]]. inversion bad.
Qed.

Fixpoint tower n := match n with 0 => atom | S k => ty (tower k) end.
Lemma fits i k : room i (tower k) <-> k <= i.
Proof.
  revert i. induction k as [|k ih]; intros i; cbn [tower].
  - split;[lia|constructor].
  - split.
    + intro h. inversion h;subst. match goal with h:room _ (tower k) |- _ => apply ih in h end. lia.
    + destruct i;[lia|]. intro h. constructor. apply ih. lia.
Qed.

Lemma reads i k : D (U 0 i) (tower k) <-> k <= i.
Proof.
  split.
  - intro h. pose proof (proj2 (room_u h)) as p. apply fits in p. lia.
  - intro le. destruct i as [|i].
    + replace k with 0 by lia. now left.
    + right. split;[lia|apply fits;lia].
Qed.

Lemma ranks i j : eqv (D (U 0 i)) (D (U 0 j)) -> i = j.
Proof.
  intro e. apply Nat.le_antisymm.
  - apply reads,e,reads,le_n.
  - apply reads,e,reads,le_n.
Qed.

Lemma root i : D (U 0 i) atom.
Proof. exact (proj2 (reads i 0) (Nat.le_0_l _)). Qed.

(** A gap immediately above zero provides a second test on types
    of level one, while keeping Prop thin. *)
Definition shift i := match i with 0 => 0 | S k => S (S k) end.

Lemma shift_inj i j : shift i = shift j -> i = j.
Proof. destruct i,j;cbn;lia. Qed.
Lemma shift_imax i j :
  shift (vlevel_imax_nat i j) = vlevel_imax_nat (shift i) (shift j).
Proof. destruct j;[reflexivity|]. destruct i;cbn [vlevel_imax_nat shift Nat.max];reflexivity. Qed.

Section Interpret.
Variable ls : list nat.
Variable c : Syntax.name -> list VLevel -> Val.
Local Abbreviation sorts := (fun u => U 0 (shift (vlevel_eval ls u))).
Local Abbreviation val := (ConstantGraph.denote sorts c).

Lemma enough s A b : large ls A -> finite_in (paint b) (D (val s A)).
Proof. destruct A;cbn [large];intro h;try contradiction. apply high. destruct (vlevel_eval ls v);cbn;lia. Qed.

Theorem palette G f :
  exists s, ConstantGraph.Env sorts c G s /\ colored G s f.
Proof.
  revert f. induction G as [|A G ih]; intro f.
  - exists (fun _ _ => False). split;[exact I|].
    split;intros i [B [bad _]];destruct i;discriminate.
  - destruct (ih (fun i => f (S i))) as [s [g cl]].
    destruct (choose ls A) as [a|n].
    + exists (push s (C (val s A) (paint (f 0)))).
      split;[apply ConstantGraph.extend;[exact g|apply C_el]|].
      exact (@up_colored G A s _ ls f cl (fun _ => @color _ (f 0) (@enough s A (f 0) a))).
    + exists (push s (C (val s A) [])).
      split;[apply ConstantGraph.extend;[exact g|apply C_el]|].
      exact (@up_colored G A s _ ls f cl (fun h => False_ind _ (n h))).
Qed.

(** A term in the tree fragment always offers some output token
    under a live assignment. Add the requested input token to the
    finite support to read back an arbitrary domain observation. *)
Lemma supports s G A L : live G s -> finite_in L (D (val s A)) ->
  exists F, finite_in L (fun x => In x F) /\ finite_in F (D (val s A)) /\
    live (A::G) (push s (C (val s A) F)).
Proof.
  intros live' inp. destruct (choose ls A) as [a|n].
  - exists (ty (ty atom)::L). split; [intros x m;now right|]. split.
    + intros x [<-|m];[exact (@enough s A false a _ (or_introl eq_refl))|now apply inp].
    + apply (@up_live G A s _ ls live'). intro _h. split.
      * exact (@enough s A false a _ (or_introl eq_refl)).
      * exists (ty (ty atom)). split;[now left|constructor].
  - exists L. split; [intros x m;exact m|]. split;[exact inp|].
    apply (@up_live G A s _ ls live'). contradiction.
Qed.

Lemma occupied G e : tree G e -> forall s, live G s -> exists t, D (val s e) t.
Proof.
  induction 1 as [G i r|G u|G A B p a q b];intros s h.
  - exists (ty atom). exact (h i r).
  - exists atom. apply root.
  - destruct (@supports s G A [] h ltac:(intros z bad;inversion bad)) as [F [_ [fit good]]].
    destruct (b _ good) as [t out]. exists (arr F t). exact (conj fit out).
Qed.

Lemma domain G A B s A' B' :
  tree (A::G) B -> live G s ->
  sub (D (val s (VForallE A B))) (D (pi A' B')) -> sub (D (val s A)) (D A').
Proof.
  intros tree' good h t seen.
  destruct (@supports s G A [t] good ltac:(intros z [<-|[]];exact seen)) as [F [mem [fit ok]]].
  destruct (occupied tree' ok) as [w out].
  exact (proj1 (h (arr F w) (conj fit out)) t (mem t (or_introl eq_refl))).
Qed.
End Interpret.

Print Assumptions choose.
Print Assumptions up_live.
Print Assumptions up_colored.
Print Assumptions high.
Print Assumptions color.
Print Assumptions fits.
Print Assumptions reads.
Print Assumptions ranks.
Print Assumptions root.
Print Assumptions enough.
Print Assumptions palette.
Print Assumptions supports.
Print Assumptions occupied.
Print Assumptions domain.
Print Assumptions shift_inj.
Print Assumptions shift_imax.
