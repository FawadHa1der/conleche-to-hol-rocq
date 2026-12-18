(** The same optimization bypasses towers of beta contractions, with
    a fixed universe ceiling. [num k] uses Church exponentiation at a
    single, predicative level. It instantiates its argument on [X -> X],
    which has the same universe as [X]. *)
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsSpeed EquationsProof NestRun.
Import ListNotations FastInference.
Set Implicit Arguments.
Unset Strict Implicit.

Module Tower.
Import Squaring.

Definition type1 := VSort (VLSucc (VLSucc VLZero)).
Definition endo X := VForallE X (vlift X).
Definition numeral := VForallE type1 (endo (endo (VBVar 0))).
Definition one := VLam type1 (VLam (endo (VBVar 0)) (VBVar 0)).
Definition twice X :=
  VLam (endo X) (VLam (vlift X) (VApp (VBVar 1) (VApp (VBVar 1) (VBVar 0)))).

(** [power n X f = n (X -> X) (fun g x => g (g x)) f]. *)
Definition power := VLam numeral (VLam type1 (VLam (endo (VBVar 0))
  (VApp (VApp (VApp (VBVar 2) (endo (VBVar 1))) (twice (VBVar 1))) (VBVar 0)))).

Fixpoint num k :=
  match k with 0 => one | S j => VApp power (num j) end.
Definition term k := VApp (VApp (VApp (num k) ty) ident) prop.

Fixpoint tower k :=
  match k with 0 => 1 | S j => 2 ^ tower j end.

Lemma num_checked k G : checkedInfer FastInference.compare 2 0 G (num k) = respond numeral.
Proof.
  induction k; [reflexivity|].
  change (continueWith (checkedInfer FastInference.compare 2 0 G power) (fun F =>
    continueWith (checkedInfer FastInference.compare 2 0 G (num k)) (fun T =>
      checkApplication FastInference.compare 2 G F T (num k))) = respond numeral).
  rewrite IHk. reflexivity.
Qed.

Lemma term_checked k G : checkedInfer FastInference.compare 2 0 G (term k) = respond ty.
Proof.
  cbn [term checkedInfer]. rewrite num_checked. reflexivity.
Qed.

Lemma closed_endo X : vclosed X -> vclosed (endo X).
Proof.
  intro h. unfold endo, vlift. rewrite (@vclosedN_vliftN_eq X 1 0 h).
  split; [exact h|]. exact (@vclosedN_mono _ 0 1 ltac:(lia) h).
Qed.

Lemma closed_twice X : vclosed X -> vclosed (twice X).
Proof.
  intro h. unfold twice, vlift. rewrite (@vclosedN_vliftN_eq X 1 0 h).
  split; [now apply closed_endo|]. split; [exact (@vclosedN_mono _ 0 1 ltac:(lia) h)|].
  cbn [vclosedN]. repeat split; lia.
Qed.

Lemma closed_num k : vclosed (num k).
Proof.
  induction k; cbn [num]; [|split; [|exact IHk]]; vm_compute; repeat split; lia.
Qed.

Lemma closed_term k : vclosed (term k).
Proof.
  split; [split; [split; [apply closed_num|exact I]|split; [exact I|cbn;lia]]|exact I].
Qed.

Lemma same_term k : same (term k) (term k) = true.
Proof.
  assert (e : same (num k) (num k) = true).
  { induction k; [reflexivity|exact IHk]. }
  unfold term. cbn [same]. now rewrite e.
Qed.

Definition args k := [term k].
Definition argId k := VApp (VLam (term k) (VBVar 0)) (VBVar 0).

Theorem quick_infer k : attempt 2 0 (args k) (argId k) = respond (term k).
Proof.
  unfold attempt, args, argId. cbn [contextRun checkedInfer].
  unfold checkedAsType. rewrite term_checked, term_checked.
  cbn [continueWith accepted optAnd vlookup_fn nth_error].
  rewrite (@vclosedN_vliftN_eq _ 1 0 (closed_term k)).
  change (checkApplication FastInference.compare 2 [term k] (VForallE (term k) (term k))
    (term k) (VBVar 0) = respond (term k)).
  unfold checkApplication, FastInference.compare. cbn [headRun headStep].
  rewrite same_term. unfold vinst0. rewrite (vclosedN_vinst_eq _ (closed_term k)). reflexivity.
Qed.

(** A logical relation parameterized by the carrier. The type of the
    carrier stays in a single Rocq universe at every induction step. *)
Section Relation.
Context {A : Type} (R : VExpr -> A -> Prop).
Record Regular : Prop := {
  scoped : forall x a, R x a -> vclosed x;
  expand : forall x y a, vclosed x -> headStep x = Some y -> R y a -> R x a
}.

Definition EndRel f (F : A -> A) :=
  vclosed f /\ forall x a, R x a -> R (VApp f x) (F a).

Lemma closed_app f x : vclosed f -> vclosed x -> vclosed (VApp f x).
Proof. now split. Qed.

End Relation.

Section EndRelation.
Context {A : Type} {R : VExpr -> A -> Prop}.
Lemma regular_end : Regular R -> @Regular (A -> A) (EndRel R).
Proof.
  intro reg. constructor; [intros x a h; exact (proj1 h)|].
  intros x y F cx step [cy ff]. split; [exact cx|].
  intros z a rz. apply (expand reg (x:=VApp x z) (y:=VApp y z)).
  - split; [exact cx|exact (scoped reg rz)].
  - cbn [headStep]. now rewrite step.
  - exact (ff _ _ rz).
Qed.
End EndRelation.

Lemma closed_id : vclosed ident.
Proof. split; [exact I|cbn;lia]. Qed.

Lemma closed_pow : vclosed power.
Proof. vm_compute. repeat split; lia. Qed.

Lemma twice_step {X f x} : vclosed f ->
  headStep (VApp (VLam (vlift X)
    (VApp (vlift f) (VApp (vlift f) (VBVar 0)))) x) =
    Some (VApp f (VApp f x)).
Proof.
  intro cf. change (Some (VApp (vinst0 (vlift f) x)
    (VApp (vinst0 (vlift f) x) (vliftN 0 0 x))) = Some (VApp f (VApp f x))).
  rewrite !vinst0_vlift, vliftN_zero. reflexivity.
Qed.

Definition compose2 {A : Type} (F : A -> A) := fun x => F (F x).

Lemma twice_rep {A R X} :
  @Regular A R -> vclosed X -> EndRel (EndRel R) (twice X) compose2.
Proof.
  intros reg cx. split; [now apply closed_twice|].
  intros f F [cf ff]. split; [apply closed_app; [now apply closed_twice|assumption]|].
  intros x a rx. pose proof (scoped reg rx) as hx.
  apply (expand reg (y:=VApp (VLam (vlift X)
    (VApp (vlift f) (VApp (vlift f) (VBVar 0)))) x)).
  - apply closed_app; [apply closed_app; [now apply closed_twice|assumption]|assumption].
  - unfold twice, vlift. cbn [headStep vinst0 vinst vinstVar Nat.ltb Nat.leb Nat.eqb].
    rewrite (@vclosedN_vliftN_eq X 1 0 cx), (vclosedN_vinst_eq f cx). reflexivity.
  - apply (expand reg (y:=VApp f (VApp f x))).
    + unfold vlift. rewrite (@vclosedN_vliftN_eq X 1 0 cx), (@vclosedN_vliftN_eq f 1 0 cf).
      pose proof (@vclosedN_mono _ 0 1 ltac:(lia) cf) as cf'.
      unfold vclosed in *. cbn [vclosedN]. repeat split; auto; lia.
    + exact (twice_step cf).
    + exact (ff _ _ (ff _ _ rx)).
Qed.

Fixpoint times {A : Type} (n : nat) (f : A -> A) x :=
  match n with 0 => x | S n' => f (times n' f x) end.

Lemma times_plus {A} n m (f : A -> A) x : times (n+m) f x = times n f (times m f x).
Proof. induction n; cbn; congruence. Qed.

Lemma compose2_power {A} n (F : A -> A) x :
  times n compose2 F x = times (2 ^ n) F x.
Proof.
  revert x. induction n as [|n ih]; intro x; [reflexivity|].
  change (times n compose2 F (times n compose2 F x) = times (2 ^ S n) F x). rewrite ih, ih, <- times_plus. f_equal. cbn [Nat.pow]; lia.
Qed.

Definition abstraction n :=
  VLam type1 (VLam (endo (VBVar 0))
   (VApp (VApp (VApp n (endo (VBVar 1))) (twice (VBVar 1))) (VBVar 0))).
Definition specialize n X :=
  VLam (endo X) (VApp (VApp (VApp n (endo X)) (twice X)) (VBVar 0)).

Lemma abstract_step n : vclosed n -> headStep (VApp power n) = Some (abstraction n).
Proof.
  intro cn. unfold power, abstraction, endo, twice, vlift.
  cbn [headStep vinst0 vinst vinstVar vliftN vliftVar Nat.ltb Nat.leb Nat.eqb].
  now rewrite (@vclosedN_vliftN_eq n 2 0 cn).
Qed.

Lemma specialize_step n X :
  vclosed n -> vclosed X -> headStep (VApp (abstraction n) X) = Some (specialize n X).
Proof.
  intros cn cx. unfold abstraction, specialize, twice, endo, vlift.
  cbn [headStep vinst0 vinst vinstVar vliftN vliftVar Nat.add Nat.ltb Nat.leb Nat.eqb].
  rewrite (vclosedN_vinst_eq X (@vclosedN_mono _ 0 1 ltac:(lia) cn)).
  rewrite vliftN_zero, !(@vclosedN_vliftN_eq X _ 0 cx). reflexivity.
Qed.

Lemma specialize_apply n X f :
  vclosed n -> vclosed X ->
  headStep (VApp (specialize n X) f) =
  Some (VApp (VApp (VApp n (endo X)) (twice X)) f).
Proof.
  intros cn cx. unfold specialize. cbn [headStep vinst0 vinst vinstVar Nat.ltb Nat.leb Nat.eqb].
  rewrite (vclosedN_vinst_eq f cn), (vclosedN_vinst_eq f (closed_endo cx)),
    (vclosedN_vinst_eq f (closed_twice cx)), vliftN_zero. reflexivity.
Qed.

Lemma abstract_closed n : vclosed n -> vclosed (abstraction n).
Proof.
  intro cn. unfold abstraction, twice, endo, vlift. unfold vclosed.
  cbn [vclosedN vliftN vliftVar Nat.ltb Nat.leb Nat.eqb Nat.add].
  repeat split; try lia. exact (@vclosedN_mono _ 0 2 ltac:(lia) cn).
Qed.

Lemma specialize_closed n X : vclosed n -> vclosed X -> vclosed (specialize n X).
Proof.
  intros cn cx. unfold specialize.
  assert (cc : vclosed (VApp (VApp n (endo X)) (twice X)))
    by (apply closed_app; [apply closed_app; [assumption|now apply closed_endo]|now apply closed_twice]).
  split; [now apply closed_endo|]. split; [exact (@vclosedN_mono _ 0 1 ltac:(lia) cc)|cbn;lia].
Qed.

Lemma head_left f g x : headStep f = Some g -> headStep (VApp f x) = Some (VApp g x).
Proof. cbn [headStep]. now intros ->. Qed.

Lemma one_step X : vclosed X -> headStep (VApp one X) = Some (VLam (endo X) (VBVar 0)).
Proof.
  intro cx. unfold one, endo, vlift.
  cbn [headStep vinst0 vinst vinstVar vliftN vliftVar Nat.add Nat.ltb Nat.leb Nat.eqb].
  rewrite vliftN_zero, !(@vclosedN_vliftN_eq X _ 0 cx). reflexivity.
Qed.

Lemma num_rep k :
  forall (A : Type) (R : VExpr -> A -> Prop) X, Regular R -> vclosed X ->
  EndRel (EndRel R) (VApp (num k) X) (times (tower k)).
Proof.
  induction k as [|k ih]; intros A R X reg cx.
  - apply (expand (regular_end (regular_end reg)) (y:=VLam (endo X) (VBVar 0))).
    + exact (closed_app (closed_num 0) cx).
    + exact (one_step cx).
    + split; [split; [now apply closed_endo|cbn; lia]|].
      intros f F [cf ff]. split.
      * apply closed_app; [split; [now apply closed_endo|cbn;lia]|assumption].
      * intros x a rx. apply (expand reg (y:=VApp f x)).
        -- apply closed_app; [apply closed_app; [split; [now apply closed_endo|cbn; lia]|assumption]|
             exact (scoped reg rx)].
        -- change (Some (VApp (vliftN 0 0 f) x) = Some (VApp f x)). now rewrite vliftN_zero.
        -- exact (ff _ _ rx).
  - pose proof (closed_num k) as cn.
    apply (expand (regular_end (regular_end reg)) (y:=VApp (abstraction (num k)) X)).
    + exact (closed_app (closed_num (S k)) cx).
    + exact (head_left X (abstract_step cn)).
    + apply (expand (regular_end (regular_end reg)) (y:=specialize (num k) X)).
      * exact (closed_app (abstract_closed cn) cx).
      * exact (specialize_step cn cx).
      * split; [exact (specialize_closed cn cx)|].
        intros f F rf.
        apply (expand (regular_end reg)
          (y:=VApp (VApp (VApp (num k) (endo X)) (twice X)) f)).
        -- exact (closed_app (specialize_closed cn cx) (proj1 rf)).
        -- exact (specialize_apply f cn cx).
        -- pose proof (ih (A -> A) (EndRel R) (endo X) (regular_end reg)
             (closed_endo cx)) as big.
           destruct (proj2 (proj2 big _ _ (twice_rep reg cx)) _ _ rf) as [ok small].
           split; [exact ok|]. intros x a rx. cbn [tower]. rewrite <- compose2_power.
           exact (small _ _ rx).
Qed.

(** Instantiating the carrier by lower bounds on beta cost. *)
Definition Hard x k := vclosed x /\ headRun k x = None.

Lemma hard_regular : Regular Hard.
Proof.
  constructor; [intros x k hx; exact (proj1 hx)|].
  intros x y k cx step [_ time]. split; [exact cx|].
  destruct k as [|k]; [reflexivity|]. cbn [headRun]. rewrite step.
  destruct (headRun k y) as [u|] eqn:e; [|reflexivity].
  pose proof (headRun_mono e (Nat.le_succ_diag_r k)) as bad. congruence.
Qed.

Lemma hard_id : EndRel Hard ident S.
Proof.
  split; [exact closed_id|]. intros x k [cx time].
  split; [exact (closed_app closed_id cx)|].
  change (headRun k (vliftN 0 0 x) = None). now rewrite vliftN_zero.
Qed.

Lemma times_succ k : times k S 0 = k.
Proof. induction k; cbn; congruence. Qed.

Theorem head_lower_bound k : headRun (tower k) (term k) = None.
Proof.
  pose proof (num_rep k (X:=ty) hard_regular I) as rep.
  pose proof (proj2 (proj2 rep _ _ hard_id) prop 0 (conj I eq_refl)) as speed.
  rewrite times_succ in speed. exact (proj2 speed).
Qed.

Theorem tower_inference k :
  VCtxWF venv_empty 0 (args k) /\ VInferType venv_empty 0 vpat_empty (args k) (argId k) (term k).
Proof. apply synthesize_exact. symmetry. exact (attempt_exact (quick_infer k)). Qed.

Lemma term_inference k G n : 1 <= n -> inferTypeRun n G (term k) = Some ty.
Proof.
  intro le. cbn [term inferTypeRun].
  assert (h : inferTypeRun n G (num k) = Some numeral).
  { induction k as [|k ih]; [reflexivity|]. destruct n; [lia|reflexivity]. }
  rewrite h. destruct n; [lia|reflexivity].
Qed.

Lemma no_term_proof k G n : isProof n G (term k) <> Some true.
Proof.
  destruct n as [|n].
  - unfold isProof. destruct (inferTypeRun 0 G (term k)) as [T|]; try discriminate.
    destruct (inferTypeRun 0 G T); discriminate.
  - unfold isProof. rewrite (term_inference k G (proj1 (Nat.succ_le_mono 0 n) (Nat.le_0_l n))).
    discriminate.
Qed.

Lemma baseline k :
  rawInfer (S (tower k)) 0 (args k) (argId k) = None.
Proof.
  set (n := tower k).
  destruct (rawInfer (S n) 0 (args k) (argId k)) as [o|] eqn:h; [|reflexivity].
  pose proof (proj2 (rawInfer_exact h _) (tower_inference k)) as e. subst o.
  unfold rawInfer in h.
  destruct (contextRun runGeneral (S n) 0 (args k)) as [[|]|]; try discriminate.
  unfold argId, args in h. cbn [checkedInfer] in h. unfold vlookup_fn in h.
  cbn [nth_error] in h. rewrite (@vclosedN_vliftN_eq _ 1 0 (closed_term k)) in h.
  destruct (checkedInfer runGeneral (S n) 0 [term k] (term k)) as [[X|]|]; try discriminate.
  cbn [continueWith] in h. destruct (NestAsSort.checkSortHead (S n) X) as [[u|]|]; try discriminate.
  cbn [continueWith respond] in h. unfold checkApplication in h. cbn [headRun headStep] in h.
  unfold runGeneral in h.
  destruct (inferTypeRun (S n) [term k] (term k)) as [T|]; try discriminate.
  destruct (runTypes (S n) [term k] T T) as [[|]|]; try discriminate.
  cbn [optAnd runConvert] in h.
  destruct (isProof n [term k] (term k)) as [[|]|] eqn:q; [| |discriminate].
  - exfalso. exact (@no_term_proof k [term k] n q).
  - unfold n in h. rewrite head_lower_bound in h. discriminate.
Qed.

Lemma size_formula k : nodes (argId k) + nodes (term k) =
  (nodes (argId 0) + nodes (term 0)) + (2 * S (nodes power)) * k.
Proof.
  assert (h : nodes (num k) = nodes one + S (nodes power) * k).
  { induction k as [|k ih]; [rewrite Nat.mul_0_r, Nat.add_0_r; reflexivity|].
    change (S (nodes power + nodes (num k)) = nodes one + S (nodes power) * S k).
    rewrite Nat.mul_succ_r; lia. }
  unfold argId, term. cbn [nodes num]. rewrite h. lia.
Qed.

Theorem tower_fuel_gap k :
  VInferType venv_empty 0 vpat_empty (args k) (argId k) (term k) /\
  (forall n, n <= S (tower k) -> rawInfer n 0 (args k) (argId k) = None) /\
  attempt 2 0 (args k) (argId k) = respond (term k).
Proof.
  split; [exact (proj2 (tower_inference k))|]. split; [|apply quick_infer].
  intros n le. destruct (rawInfer n 0 (args k) (argId k)) as [o|] eqn:h; [|reflexivity].
  pose proof (@rawInfer_stable n (S (tower k)) 0 (args k) (argId k) le o h) as bad.
  rewrite baseline in bad. discriminate.
Qed.

Example fast_tower_20 : fast_synthesize 0 (args 20) (argId 20) = Some (term 20).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions num_rep.
Print Assumptions head_lower_bound.
Print Assumptions size_formula.
Print Assumptions tower_fuel_gap.
Print Assumptions fast_tower_20.
End Tower.
