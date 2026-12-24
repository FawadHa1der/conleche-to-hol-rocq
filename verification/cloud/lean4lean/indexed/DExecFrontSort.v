(** Inference under an arbitrary stack of additional binders.
    All leaves access the same selector through de Bruijn indices. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase GateMinors.
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

Definition lookup g p : Prop :=
  nth_error (bound_context g) p = Some {| binding_type := eT one; binding_value := None |}.

Lemma level_ok t : level_has_meta (univ t) = false /\ level_wf [] (univ t) = true.
Proof.
  induction t as [|a [ha wa] b [hb wb]];[now split|].
  cbn [univ level_has_meta level_wf]. now rewrite ha,wa,hb,wb.
Qed.

Lemma checked t : check_level [] (univ t) = Accept tt.
Proof. unfold check_level. destruct (level_ok t) as [a b]. now rewrite a,b. Qed.

Definition step n mode g :=
  infer_step (checker (S n) ds []) (S n) ds [] mode g.

Definition atm := EApp (EBVar 0) (EBVar 1).
Definition binders g p := push_binding (push_binding g (fibre (EBVar p)) None)
  (pi (fibre (EBVar (S p))) (ESort LZero)) None.

Lemma app n g p :
  step n true (binders g p) atm = Accept (ESort LZero).
Proof.
  change ((_ <- (z <- defeq_method (checker (S n) ds []) (binders g p)
    (fibre (EBVar (S (S p)))) (fibre (EBVar (S (S p)))) ;; require z TypeMismatch) ;;
      Accept (ESort LZero)) = Accept (ESort LZero)).
  rewrite CrossBase.defeq_alpha;[reflexivity|].
  change (Nat.eqb p p = true). apply Nat.eqb_refl.
Qed.

Lemma arrow n mode g a b u v :
  step n mode g a = Accept (ESort u) -> check_level [] u = Accept tt ->
  step n mode (push_binding g a None) b = Accept (ESort v) -> check_level [] v = Accept tt ->
  step n mode g (pi a b) = Accept (ESort (LIMax u v)).
Proof.
  unfold step,pi. intros ha hu hb hv.
  cbn [infer_step]. rewrite ha. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by assumption. cbn [Syntax.bind].
  rewrite hb. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by assumption. reflexivity.
Qed.

From Joint Require ShapeFrontSort.
Lemma indexed_leaf n mode g p : lookup g p ->
  step n mode g (atom p) = Accept (ESort branch).
Proof.
  intro h. unfold atom,cell,branch.
  apply arrow;[apply ShapeFrontSort.indexed_leaf;exact h|reflexivity| |reflexivity].
  apply arrow;[|reflexivity|destruct mode;[apply app|reflexivity]|reflexivity].
  apply arrow;[apply ShapeFrontSort.indexed_leaf;exact h|reflexivity|reflexivity|reflexivity].
Qed.

Lemma tree_sort n mode t g p x :
  (forall g p, lookup g p -> step n mode g (x p) = Accept (ESort branch)) ->
  lookup g p -> step n mode g (ty t x p) = Accept (ESort (univ t)).
Proof.
  intros leaf_ok. revert g p. induction t as [|a ih b jh];intros g p good.
  - now apply leaf_ok.
  - unfold step in *. cbn [ty infer_step univ].
    rewrite ih by assumption. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply checked. cbn [Syntax.bind].
    rewrite jh by exact good. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply checked. reflexivity.
Qed.

Lemma constant_sort n mode t g b p :
  step n mode g (ty t (fun _ => closed (tag_type b)) p) = Accept (ESort (univ t)).
Proof.
  revert g p. induction t as [|a ih c jh];intros g p.
  - destruct mode,b;reflexivity.
  - unfold step in *. cbn [ty infer_step univ].
    rewrite ih. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply checked. cbn [Syntax.bind].
    rewrite jh. cbn [Syntax.bind].
    rewrite CrossBase.whnf_sort by apply checked. reflexivity.
Qed.

Definition family_type t := EPi NameAnon BDefault (eT one)
  (EPi NameAnon BDefault (fibre (EBVar 0)) (ESort (kind t))).

Lemma family_sort t n mode g :
  step n mode g (family t) = Accept (family_type t).
Proof.
  pose proof (@tree_sort n mode (fork t t)
    (push_binding (push_binding g (eT one) None) (fibre (EBVar 0)) None)
    1 atom (@indexed_leaf n mode) eq_refl) as ok.
  destruct mode;unfold step,family,SwitchKey.lam in *;
    cbn [infer_step];rewrite ok;reflexivity.
Qed.

Print Assumptions app.
Print Assumptions arrow.
Print Assumptions level_ok.
Print Assumptions checked.
Print Assumptions indexed_leaf.
Print Assumptions tree_sort.
Print Assumptions constant_sort.
Print Assumptions family_sort.
