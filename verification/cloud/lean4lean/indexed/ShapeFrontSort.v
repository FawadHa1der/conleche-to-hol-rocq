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
From Joint Require Import SyncFilter SyncDetect ShapeBase.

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

Lemma indexed_leaf n mode g p : lookup g p ->
  step n mode g (fibre (EBVar p)) = Accept (ESort LZero).
Proof.
  intro h. unfold lookup in h. unfold step,fibre.
  cbn [infer_step]. rewrite h.
  destruct mode;reflexivity.
Qed.

Lemma tree_sort n mode t g p x :
  (forall g p, lookup g p -> step n mode g (x p) = Accept (ESort LZero)) ->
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
  step n mode g (ty t (fun _ => tag_type b) p) = Accept (ESort (univ t)).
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
    1 (fun p => fibre (EBVar p)) (@indexed_leaf n mode) eq_refl) as ok.
  destruct mode;unfold step,family,SwitchKey.lam in *;
    cbn [infer_step];rewrite ok;reflexivity.
Qed.

Print Assumptions level_ok.
Print Assumptions checked.
Print Assumptions indexed_leaf.
Print Assumptions tree_sort.
Print Assumptions constant_sort.
Print Assumptions family_sort.
