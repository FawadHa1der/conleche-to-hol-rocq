(** An arbitrary nonempty path of successful comparisons between
    terms at one source type costs at most one extra raw fuel unit
    for the endpoints. No typing theorem for the global list is used. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require BottomRawInfer BottomCompare.
From Joint Require Import BottomRaw.
From Joint Require Import BottomRawBound.

Lemma paint_eq a b : expr_eqb (paint a) (paint b)=true -> paint a=paint b.
Proof.
  revert b. induction a as [i|x ix y iy];intros [j|u v].
  - reflexivity.
  - destruct u;discriminate.
  - destruct x;discriminate.
  - cbn [paint expr_eqb]. rewrite Bool.andb_true_iff.
    intros [l r]. now rewrite (ix _ l),(iy _ r).
Qed.


Lemma syntactic t u :
  expr_eqb (body t) (body u)=true -> body t=body u.
Proof.
  revert u. induction t as [i|x t ih|f jf a ja];intros [j|y u|g b];try discriminate.
  - intro eq. change ((i =? j)=true) in eq. apply Nat.eqb_eq in eq. now subst.
  - rewrite !BottomView.lambda. cbn [expr_eqb]. rewrite Bool.andb_true_iff.
    intros [dom rest].
    now rewrite (@paint_eq x y dom),(ih _ rest).
  - change (body (Arrows.app ?x ?y)) with (EApp (body x) (body y)).
    cbn [expr_eqb]. rewrite Bool.andb_true_iff.
    intros [fn arg]. now rewrite (jf _ fn),(ja _ arg).
Qed.

Lemma shortcut t u :
  core_alpha_eq (body t) (body u)=true -> body t=body u.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:k;[|discriminate].
  intro. apply syntactic. now apply core_alpha_sound in k.
Qed.

Fixpoint via a f (x y:expr) {struct a} : Prop :=
  S (fallback a) <= f \/
  (x=y /\ core_alpha_eq x y=true /\ 1<=f) \/
  match a,x,y with
  | arr p q, ELam _ _ _ t, ELam _ _ _ u =>
    1<=f /\ self p <= f-1 /\ via q (f-1) t u
  | _,_,_ => False
  end.

Lemma open_via a f x y :
  via a f x y <->
  S (fallback a) <= f \/
  (x=y /\ core_alpha_eq x y=true /\ 1<=f) \/
  match a,x,y with
  | arr p q, ELam _ _ _ t, ELam _ _ _ u =>
    1<=f /\ self p <= f-1 /\ via q (f-1) t u
  | _,_,_ => False
  end.
Proof. destruct a;reflexivity. Qed.

Lemma transitive a f x y z : via a f x y -> via a f y z -> via a f x z.
Proof.
  revert f x y z. induction a as [i|p ip q iq];intros f x y z l r.
  all: apply open_via in l;apply open_via in r;apply open_via.
  all: destruct l as [low|[[eq rest]|l]];[now left|subst;tauto|];
       destruct r as [low|[[eq rest]|r]];[now left|subst;tauto|];right;right.
  - contradiction.
  - destruct x,y,z;try contradiction.
    destruct l as [one [le left]],r as [_ [_ right]]. split;[assumption|].
    split;[assumption|]. eapply iq;eassumption.
Qed.

Lemma price_step t u a :
  price t u a =
  if core_alpha_eq (body t) (body u) then 1 else
  match t,u,a with
  | Arrows.lam _ v,Arrows.lam _ w,arr x y => S (Nat.max (self x) (price v w y))
  | _,_,_ => S (fallback a)
  end.
Proof. destruct t;reflexivity. Qed.

Lemma enter a f t u :
  price t u a<=f -> via a f (body t) (body u).
Proof.
  revert f t u. induction a as [i|p ip q iq];intros f t u;
    rewrite price_step,open_via;destruct (core_alpha_eq _ _) eqn:k;intro bound.
  all: try (right;left;split;[apply shortcut,k|tauto]).
  all: destruct t,u;try (now left).
  right;right. rewrite !BottomView.lambda. split;[lia|]. split;[lia|]. apply iq;lia.
Qed.

Lemma leave a f t u :
  via a f (body t) (body u) -> price t u a<=S f.
Proof.
  revert f t u. induction a as [i|p ip q iq];intros f t u;
    rewrite open_via;intros [low|[[_ [k one]]|next]].
  all: try (eapply Nat.le_trans;[apply bounded|];
            eapply Nat.le_trans;[apply (proj2 (spread _))|lia]).
  all: try (rewrite price_step,k;lia).
  destruct t,u;try contradiction. rewrite !BottomView.lambda in next.
  destruct next as [one [dom rest]]. apply iq in rest.
  rewrite price_step. destruct (core_alpha_eq _ _);lia.
Qed.

Section Ambient.
Variable env : environment.
Variable G : list Arrows.tree.
Variable a : Arrows.tree.
Variable f : nat.
Definition edge t u :=
  typed (compatible bit) G t a /\ typed (compatible bit) G u a /\
  defeq f env [] (ctx G) (body t) (body u)=Accept true.

Fixpoint walk t (middle:list (tm Arrows.tree)) u :=
  match middle with
  | [] => edge t u
  | v::rest => edge t v /\ walk v rest u
  end.

Lemma connected t u : edge t u -> via a f (body t) (body u).
Proof.
  intros [l [r ok]]. rewrite (@BottomRaw.public env G t u a f l r) in ok.
  apply enter. destruct (Nat.leb_spec (price t u a) f);[assumption|discriminate].
Qed.

Theorem path t middle u :
  walk t middle u ->
  defeq (S f) env [] (ctx G) (body t) (body u)=Accept true.
Proof.
  intro h.
  assert (out : typed (compatible bit) G t a /\ typed (compatible bit) G u a /\
                via a f (body t) (body u)).
  { revert t h. induction middle as [|v rest ih];intros t h.
    - exact (conj (proj1 h) (conj (proj1 (proj2 h)) (connected h))).
    - destruct h as [first tail]. destruct (ih v tail) as [_ [last route]].
      exact (conj (proj1 first) (conj last (transitive (connected first) route))). }
  destruct out as [left [right route]]. rewrite (@BottomRaw.public env G t u a (S f) left right).
  now rewrite (proj2 (Nat.leb_le _ _) (leave route)).
Qed.

End Ambient.

Print Assumptions shortcut.
Print Assumptions transitive.
Print Assumptions enter.
Print Assumptions leave.
Print Assumptions path.
