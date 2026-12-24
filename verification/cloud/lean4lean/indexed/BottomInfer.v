(** Exact answer and first decisive fuel for open terms in any environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross BottomCompare.
From Joint Require Import AtomCost.
From Joint Require Import BottomCost.

Section Ambient.
Variable env : environment.
Definition step n g := infer_step (checker n env []) n env [] true g.

Lemma binding n g a b s :
  step n (push_binding g (paint a) None) b=answer n s ->
  step n g (ELam NameAnon BDefault (paint a) b) = answer n (bind_cost a s).
Proof.
  intros body. unfold step in *. cbn [infer_step].
  destruct n as [|n].
  - pose proof (starved env a true g) as e. unfold step in e. rewrite e. destruct s as [[|k] v];reflexivity.
  - pose proof (@BottomView.sorted env a n true g) as e. rewrite e. clear e. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply BottomLevel.checked. cbn [Syntax.bind]. rewrite body.
    destruct s as [k [v|e]];unfold answer,bind_cost;cbn [fst snd];
      destruct (Nat.leb_spec k (S n)),(Nat.leb_spec (Nat.max 1 k) (S n));try lia;reflexivity.
Qed.

Definition use n g (ft:expr) x :=
  ft' <- whnf_method (checker n env []) g ft ;;
  match ft' with
  | EPi _ _ a b =>
    ignored <- (ty <- step n g x ;;
      ok <- application_type_defeq (checker n env []) g x a ty ;;
      require ok TypeMismatch) ;;
    Accept (instantiate b x)
  | _ => Reject ExpectedPi
  end.

Lemma atom n g i p x s :
  step n g (emit p x)=answer n s ->
  use n g (paint (leaf i)) (emit p x)=answer n (forced s).
Proof.
  intro arg. destruct n as [|n].
  - destruct s as [k [v|e]];unfold answer,forced;cbn [fst snd];destruct k;reflexivity.
  - unfold use. cbn [paint]. unfold bottom. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    rewrite arg. unfold application_type_defeq. rewrite AtomView.eager.
    destruct s as [k [v|e]];unfold answer,forced;cbn [fst snd].
    + destruct (Nat.leb_spec k (S n)) as [le|past].
      * cbn [outcome Syntax.bind].
        pose proof (@BottomCross.left env g v (S n)) as cmp.
        unfold BottomCross.conv in cmp. rewrite cmp.
        destruct (Nat.leb_spec 4 (S n)),(Nat.leb_spec (Nat.max 4 k) (S n));try lia;reflexivity.
      * match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
    + destruct (Nat.leb_spec k (S n)),(Nat.leb_spec (Nat.max 1 k) (S n));try lia;reflexivity.
Qed.

Lemma product n g a b p x s :
  step n g (emit p x) = answer n s ->
  use n g (paint (arr a b)) (emit p x) = answer n (supplied a b s).
Proof.
  intro arg. destruct n as [|n].
  - destruct s as [k [v|e]];unfold answer,supplied;cbn [fst snd];match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end;reflexivity.
  - unfold use. cbn [paint]. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    rewrite arg. unfold application_type_defeq. rewrite AtomView.eager.
    destruct s as [k [v|e]];unfold answer,supplied;cbn [fst snd].
    + destruct (Nat.leb_spec k (S n)) as [le|past].
      * cbn [outcome Syntax.bind].
        unfold instantiate. rewrite BottomView.subst.
        pose proof (BottomCompare.compare env a v (S n) g) as cmp.
        unfold BottomCompare.conv in cmp. rewrite cmp.
        destruct (Nat.leb_spec (BottomCompare.bill a v) (S n)),
          (Nat.leb_spec (Nat.max 1 (Nat.max k (BottomCompare.bill a v))) (S n));
          try lia;destruct (BottomCompare.same a v);reflexivity.
      * match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
    + destruct (Nat.leb_spec k (S n)),(Nat.leb_spec (Nat.max 1 k) (S n));try lia;reflexivity.
Qed.

Lemma application n g f p x sf sx :
  step n g f=answer n sf -> step n g (emit p x)=answer n sx ->
  step n g (EApp f (emit p x))=answer n (apply_cost sf sx).
Proof.
  intros fn arg.
  change ((ty <- step n g f ;; use n g ty (emit p x)) = answer n (apply_cost sf sx)).
  rewrite fn. destruct sf as [k [[i|a b]|e]];[| |unfold answer;cbn [fst snd apply_cost];destruct (k <=? n);reflexivity].
  - cbn [apply_cost fst snd]. unfold answer at 1 2. cbn [fst snd].
    destruct (Nat.leb_spec k n).
    + cbn [outcome Syntax.bind]. rewrite (@atom n g i p x sx arg).
      unfold answer. destruct (Nat.leb_spec (fst (forced sx)) n),
        (Nat.leb_spec (Nat.max k (fst (forced sx))) n);try lia;reflexivity.
    + match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
  - cbn [apply_cost fst snd]. unfold answer at 1 2. cbn [fst snd].
    destruct (Nat.leb_spec k n).
    + cbn [outcome Syntax.bind]. rewrite (@product n g a b p x sx arg).
      unfold answer. destruct (Nat.leb_spec (fst (supplied a b sx)) n),
        (Nat.leb_spec (Nat.max k (fst (supplied a b sx))) n);try lia;reflexivity.
    + match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end. reflexivity.
Qed.

Theorem cost n G t :
  step n (ctx G) (body t)=answer n (analyze G t).
Proof.
  revert G. induction t as [i|a b ih|f jf x jx];intros G;cbn [analyze].
  - unfold step,body. cbn [emit infer_step]. rewrite BottomCost.lookup.
    destruct (nth_error G i) as [a|];[cbn [option_map binding_type];rewrite BottomView.lift|];reflexivity.
  - rewrite BottomView.lambda. apply binding. exact (ih (a::G)).
  - unfold body. cbn [emit]. apply application;[apply jf|apply jx].
Qed.

Theorem public G t f :
  infer f env [] (ctx G) (body t) =
  let s := analyze G t in
  if S (fst s) <=? f then outcome (snd s) else Decline OutOfFuel.
Proof.
  destruct f as [|n];[reflexivity|]. exact (@cost n G t).
Qed.

End Ambient.

Print Assumptions binding.
Print Assumptions atom.
Print Assumptions product.
Print Assumptions application.
Print Assumptions cost.
Print Assumptions public.
