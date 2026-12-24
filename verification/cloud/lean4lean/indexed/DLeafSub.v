(** The two occurrences of the open index are one binder apart.
    Both receive the same closed substitution. In particular the
    local application P x survives simultaneous substitution. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey
  SyncSample ShapeBase DLeafBase.
From Joint Require ShapeCompare ShapeSub.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition body t p := ty t atom p.

Lemma lift_body t a p q : p < q -> lift a q (body t p) = body t p.
Proof.
  revert p q. induction t as [|u l v r];intros p q h.
  - change (cell (fibre (EBVar (if q <=? p then a+p else p)))
        (fibre (EBVar (if S q <=? S p then a+S p else S p))) = atom p).
    rewrite (proj2 (Nat.leb_gt q p) h), (proj2 (Nat.leb_gt (S q) (S p)) ltac:(lia)). reflexivity.
  - unfold body in *. cbn [ty lift]. rewrite l,r by lia. reflexivity.
Qed.

Lemma subst_body t x p q : p < q -> subst q x (body t p) = body t p.
Proof.
  revert p q. induction t as [|u l v r];intros p q h.
  - unfold body,atom,cell,pi,fibre. cbn [ty subst].
    rewrite (proj2 (Nat.eqb_neq p q) ltac:(lia)), (proj2 (Nat.ltb_ge q p) ltac:(lia)).
    rewrite (proj2 (Nat.eqb_neq (S p) (S q)) ltac:(lia)), (proj2 (Nat.ltb_ge (S q) (S p)) ltac:(lia)).
    reflexivity.
  - unfold body in *. cbn [ty subst]. rewrite l,r by lia. reflexivity.
Qed.

Lemma lift_family t a p : lift a p (family t) = family t.
Proof.
  unfold family,SwitchKey.lam. cbn [lift].
  pose proof (@lift_body (fork t t) a 1 (S (S p)) ltac:(lia)) as l. unfold body in l. now rewrite l.
Qed.

Lemma subst_family t p x : subst p x (family t) = family t.
Proof.
  unfold family,SwitchKey.lam. cbn [subst].
  pose proof (@subst_body (fork t t) x 1 (S (S p)) ltac:(lia)) as l. unfold body in l. now rewrite l.
Qed.

Lemma lift_index k c a p : lift a p (index k c) = index k c.
Proof.
  apply ShapeSub.lift_index.
Qed.

Lemma beta_body t p x y :
  (forall a, lift a 0 x = x) ->
  subst_many p [y;x] (body t (S p)) = fixed t (closed (fibre x)).
Proof.
  intro stable. revert p. induction t as [|u l v r];intro p.
  - change (cell (subst_many p [y;x] (ShapeSub.body leaf (S p)))
             (subst_many (S p) [y;x] (ShapeSub.body leaf (S (S p)))) = closed (fibre x)).
    rewrite !ShapeSub.beta_body by exact stable. reflexivity.
  - unfold body in *. rewrite ShapeCompare.fixed_pair. cbn [ty subst_many]. now rewrite l,r.
Qed.

Lemma beta t k c j b :
  core_beta (family t) [index k c; major j b] = at_index (fork t t) k c.
Proof. exact (@beta_body (fork t t) 0 (index k c) (major j b) (fun a => lift_index k c a 0)). Qed.

Lemma beta_tag t d x : core_beta (family t) [branch_index d;x] = statement t d.
Proof.
  apply (@beta_body (fork t t) 0 (branch_index d) x).
  intro a. destruct d;reflexivity.
Qed.

Lemma lift_tag t d a p : lift a p (at_tag t d) = at_tag t d.
Proof.
  unfold at_tag. revert p. induction t as [|u l v r];intro p;[destruct d;reflexivity|].
  rewrite ShapeCompare.fixed_pair. cbn [lift]. now rewrite l,r.
Qed.

Lemma subst_tag t d p x : subst p x (at_tag t d) = at_tag t d.
Proof.
  unfold at_tag. revert p. induction t as [|u l v r];intro p;[destruct d;reflexivity|].
  rewrite ShapeCompare.fixed_pair. cbn [subst]. now rewrite l,r.
Qed.

Lemma lift_arm t d a p : lift a p (arm t d) = arm t d.
Proof. unfold arm,SwitchKey.lam. cbn [lift]. pose proof (lift_tag t d a p) as l. rewrite l. reflexivity. Qed.

Lemma subst_arm t d p x : subst p x (arm t d) = arm t d.
Proof. unfold arm,SwitchKey.lam. cbn [subst]. pose proof (subst_tag t d p x) as l. rewrite l. reflexivity. Qed.

Print Assumptions lift_body.
Print Assumptions subst_body.
Print Assumptions lift_family.
Print Assumptions subst_family.
Print Assumptions lift_index.
Print Assumptions beta_body.
Print Assumptions beta.
Print Assumptions beta_tag.
Print Assumptions lift_tag.
Print Assumptions subst_tag.
Print Assumptions lift_arm.
Print Assumptions subst_arm.
