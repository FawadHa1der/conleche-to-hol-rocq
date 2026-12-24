(** The structural recursion in infer_step checks a whole program
    without paying another level per lambda or application. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.

Section Labels.
Variable bit : nat -> bool.

Definition step n g := infer_step (checker n ds []) n ds [] true g.

Lemma starved a g : step 0 g (paint bit a)=Decline OutOfFuel.
Proof.
  induction a as [i|a ia b ib];[reflexivity|].
  unfold step in *. cbn [paint infer_step]. now rewrite ia.
Qed.

Lemma binding n g a b s :
  step n (push_binding g (paint bit a) None) b=answer bit n s ->
  step n g (ELam NameAnon BDefault (paint bit a) b) = answer bit n (bind_cost a s).
Proof.
  intros body. unfold step in *. cbn [infer_step].
  destruct n as [|n].
  - pose proof (starved a g) as e. unfold step in e. rewrite e. destruct s as [[|k] v];reflexivity.
  - pose proof (@AtomView.sorted bit a n true g) as e. unfold ShapeFrontSort.step in e. rewrite e. clear e. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. cbn [Syntax.bind]. rewrite body.
    destruct s as [k [v|e]];unfold answer,bind_cost;cbn [fst snd];
      destruct (Nat.leb_spec k (S n)),(Nat.leb_spec (Nat.max 1 k) (S n));try lia;reflexivity.
Qed.

Definition use n g (ft:expr) x :=
  ft' <- whnf_method (checker n ds []) g ft ;;
  match ft' with
  | EPi _ _ a b =>
    ignored <- (ty <- step n g x ;;
      ok <- application_type_defeq (checker n ds []) g x a ty ;;
      require ok TypeMismatch) ;;
    Accept (instantiate b x)
  | _ => Reject ExpectedPi
  end.

Lemma atom n g i x : use n g (paint bit (leaf i)) x =
  if 2 <=? n then Reject ExpectedPi else Decline OutOfFuel.
Proof.
  destruct n as [|[|n]];[reflexivity|reflexivity|].
  unfold use. cbn [paint]. rewrite AtomMiss.head. reflexivity.
Qed.

Lemma product n g a b p x s :
  step n g (emit p x) = answer bit n s ->
  use n g (paint bit (arr a b)) (emit p x) = answer bit n (supplied bit a b s).
Proof.
  intro arg. destruct n as [|n].
  - destruct s as [k [v|e]];unfold answer,supplied;cbn [fst snd];match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end;reflexivity.
  - unfold use. cbn [paint]. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    rewrite arg. unfold application_type_defeq. rewrite AtomView.eager.
    destruct s as [k [v|e]];unfold answer,supplied;cbn [fst snd].
    + destruct (Nat.leb_spec k (S n)) as [le|past].
      * cbn [outcome Syntax.bind].
        unfold instantiate. rewrite AtomView.subst.
        pose proof (AtomCompare.compare bit a v (S n) g) as cmp.
        unfold MotiveUnder.conv in cmp. rewrite cmp.
        destruct (Nat.leb_spec (AtomCompare.bill bit a v) (S n)),
          (Nat.leb_spec (Nat.max 1 (Nat.max k (AtomCompare.bill bit a v))) (S n));
          try lia;destruct (AtomCompare.same bit a v);reflexivity.
      * match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
    + destruct (Nat.leb_spec k (S n)),(Nat.leb_spec (Nat.max 1 k) (S n));try lia;reflexivity.
Qed.

Lemma application n g f p x sf sx :
  step n g f=answer bit n sf -> step n g (emit p x)=answer bit n sx ->
  step n g (EApp f (emit p x))=answer bit n (apply_cost bit sf sx).
Proof.
  intros fn arg.
  change ((ty <- step n g f ;; use n g ty (emit p x)) = answer bit n (apply_cost bit sf sx)).
  rewrite fn. destruct sf as [k [[i|a b]|e]];[| |unfold answer;cbn [fst snd apply_cost];destruct (k <=? n);reflexivity].
  - unfold answer at 1 2. cbn [fst snd apply_cost]. destruct (Nat.leb_spec k n).
    + cbn [outcome Syntax.bind]. rewrite atom.
      destruct (Nat.leb_spec 2 n),(Nat.leb_spec (Nat.max k 2) n);try lia;reflexivity.
    + match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
  - cbn [apply_cost fst snd]. unfold answer at 1 2. cbn [fst snd].
    destruct (Nat.leb_spec k n).
    + cbn [outcome Syntax.bind]. rewrite (@product n g a b p x sx arg).
      unfold answer. destruct (Nat.leb_spec (fst (supplied bit a b sx)) n),
        (Nat.leb_spec (Nat.max k (fst (supplied bit a b sx))) n);try lia;reflexivity.
    + match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
Qed.

Theorem cost n G p t : (forall i, p i=label_type bit i) ->
  step n (context_of bit G) (emit p t)=answer bit n (analyze bit G t).
Proof.
  revert G p. induction t as [i|a b ih|f jf x jx];intros G p labels;cbn [emit analyze].
  - unfold step. cbn [infer_step]. rewrite AtomCost.lookup.
    destruct (nth_error G i) as [a|];[cbn [option_map binding_type];rewrite AtomView.lift|];reflexivity.
  - rewrite (@AtomView.view bit a p labels). apply binding.
    apply (ih (a::G)). intro i. unfold raise. rewrite labels. unfold label_type.
    destruct (bit i);reflexivity.
  - apply application;[apply jf|apply jx];assumption.
Qed.

Theorem public G t f :
  infer f ds [] (context_of bit G) (emit (label_type bit) t) =
  let s := analyze bit G t in
  if S (fst s) <=? f then outcome bit (snd s) else Decline OutOfFuel.
Proof.
  destruct f as [|n];[reflexivity|].
  exact (@cost n G _ t (fun i => eq_refl)).
Qed.

End Labels.

Print Assumptions starved.
Print Assumptions binding.
Print Assumptions atom.
Print Assumptions product.
Print Assumptions application.
Print Assumptions cost.
Print Assumptions public.
