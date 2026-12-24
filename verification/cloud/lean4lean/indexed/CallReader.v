(** A reader for calls as well as signatures. In particular the
    constant head of the Direct recursor has a nonempty level vector. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require IndexedProject.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint arguments ps us :=
  match us with
  | [] => Some []
  | u::xs =>
      match vlevel_of_level ps u, arguments ps xs with
      | Some v, Some vs => Some (v::vs)
      | _, _ => None
      end
  end.

Fixpoint read (ps : list name) (k : nat) (e : expr) : option VExpr :=
  let binary op a b depth :=
    match read ps k a, read ps depth b with
    | Some x, Some y => Some (op x y)
    | _, _ => None
    end in
  match e with
  | EBVar i => if i <? k then Some (VBVar i) else None
  | ESort u => option_map VSort (vlevel_of_level ps u)
  | EConst n us => option_map (VConst n) (arguments ps us)
  | EApp a b => binary VApp a b k
  | ELam _ _ a b => binary VLam a b (S k)
  | EPi _ _ a b => binary VForallE a b (S k)
  | _ => None
  end.

Fixpoint context ps (bs:list binding) :=
  match bs with
  | [] => Some []
  | Build_binding ty None :: rest =>
      match read ps (length rest) ty, context ps rest with
      | Some A, Some G => Some (A::G)
      | _, _ => None
      end
  | _ => None
  end.

Lemma extends ps e k t : IndexedProject.read ps k e = Some t ->
  read ps k e = Some t.
Proof.
  revert k t. induction e; intros k t h; cbn [IndexedProject.read] in h;
    try discriminate; try exact h.
  { destruct l; [exact h|discriminate]. }
  all: destruct (IndexedProject.read ps k e1) as [x|] eqn:a; [|discriminate].
  - destruct (IndexedProject.read ps k e2) as [y|] eqn:q; [|discriminate].
    cbn [read]. rewrite (IHe1 _ _ a), (IHe2 _ _ q). exact h.
  - destruct (IndexedProject.read ps (S k) e2) as [y|] eqn:q; [|discriminate].
    cbn [read]. rewrite (IHe1 _ _ a), (IHe2 _ _ q). exact h.
  - destruct (IndexedProject.read ps (S k) e2) as [y|] eqn:q; [|discriminate].
    cbn [read]. rewrite (IHe1 _ _ a), (IHe2 _ _ q). exact h.
Qed.

Print Assumptions extends.
