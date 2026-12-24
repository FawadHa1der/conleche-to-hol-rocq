(** The target is an application of the type family. Before reaching
    the product comparison the checker inspects the successor sort. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require DLeafSub DExecLevel ShapeCompare DExecFrontSort DExecFrontExpect DLeafDecl.

Definition cmp_cost t k c d :=
  Nat.max 9 (5+k) + (if Bool.eqb c d then 3 + depth t else 1 + left_depth t).
Definition cost t k c d := Nat.max (cmp_cost t k c d) (3+spine t).

From Joint Require DExecPre DExecCross DExecCell.

Lemma bound t k c d : 9 <= cost t k c d.
Proof. unfold cost,cmp_cost. lia. Qed.

Lemma small_tree t p g :
  infer_step (checker 0 ds []) 0 ds [] false g
    (ty t atom p) = Decline OutOfFuel.
Proof.
  induction t as [|l ih r _];[reflexivity|]. cbn [ty infer_step]. now rewrite ih.
Qed.

Lemma small_call t x y :
  infer_type_method (checker 1 ds []) empty_context (EApp (EApp (family t) x) y) =
    Decline OutOfFuel.
Proof.
  change (infer_step (checker 0 ds []) 0 ds [] false empty_context
    (EApp (EApp (family t) x) y) = Decline OutOfFuel).
  unfold family,SwitchKey.lam. cbn [infer_step]. now rewrite small_tree.
Qed.

Definition charge t u k c d := Nat.max (S (DExecCross.fee t u k c d)) (3+spine t).

Lemma self t c d : DExecCross.same t t c d = Bool.eqb c d.
Proof. induction t;[reflexivity|]. cbn [DExecCross.same]. now rewrite IHt1,IHt2,andb_diag. Qed.

Lemma self_fee t k c d :
  DExecCross.fee t t k c d = DExecCell.leaf_cost k c d + (if Bool.eqb c d then depth t else left_depth t).
Proof.
  induction t as [|a l b r].
  - destruct (Bool.eqb c d);cbn [DExecCross.fee depth left_depth];lia.
  - cbn [DExecCross.fee depth left_depth]. rewrite self,l,r. destruct (Bool.eqb c d);lia.
Qed.

Lemma diagonal t k c d : charge t t k c d = cost t k c d.
Proof. unfold charge,cost,cmp_cost. rewrite self_fee. unfold DExecCell.leaf_cost,DExecCell.test. destruct (Bool.eqb c d);lia. Qed.

Lemma small_cmp t u k c j b d :
  conv 2 (target t k c j b) (statement u d) = Decline OutOfFuel.
Proof.
  unfold conv. change 2 with (S 1). rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  set (rec := inference_only _).
  set (x := target _ _ _ _ _). set (y := statement _ _).
  assert (q : core_quick rec 1 empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (i : infer_method rec empty_context x = Decline OutOfFuel) by apply small_call.
  rewrite q,s. unfold core_proof_irrel. now rewrite i.
Qed.

Lemma cross t u k c j b d f :
  conv f (target t k c j b) (statement u d) =
  if charge t u k c d <=? f then Accept (DExecCross.same t u c d) else Decline OutOfFuel.
Proof.
  assert (low : forall m, m < 3 -> (charge t u k c d <=? m) = false) by (intros;apply Nat.leb_gt;unfold charge;lia).
  destruct f as [|[|[|n]]].
  1-3: rewrite low by lia;[reflexivity || apply small_cmp].
  change (S (S (S n))) with (S (2+n)).
  unfold conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  set (rec := inference_only _).
  set (x := target _ _ _ _ _). set (y := statement _ _).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (hx : whnf_core_method rec true empty_context x = Accept (at_index (fork t t) k c)).
  { change (Accept (core_beta (family t) [index k c; major j b]) =
            Accept (at_index (fork t t) k c)).
    now rewrite DLeafSub.beta. }
  assert (hy : whnf_core_method rec true empty_context y = Accept y) by reflexivity.
  rewrite q,s. cbn [Syntax.bind].
  pose proof (DExecPre.preliminary t (index k c) (major j b) (statement u d) n) as p. fold rec (target t k c j b) x y in p.
  rewrite p. unfold charge.
  destruct (Nat.leb_spec (S (S (spine t))) (2+n)) as [ok|small].
  - cbn [Syntax.bind]. rewrite hx,hy. cbn [Syntax.bind core_lazy_delta].
    unfold rec,y. rewrite DExecCross.quick.
    destruct (Nat.leb_spec (S (DExecCross.fee t u k c d)) (S (2+n))),
      (Nat.leb_spec (Nat.max (S (DExecCross.fee t u k c d)) (3+spine t)) (S (2+n)));try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (S (DExecCross.fee t u k c d)) (3+spine t)) (S (2+n)));[lia|reflexivity].
Qed.

Theorem different_headers t u k c j b d f :
  defeq f ds [] empty_context (target t k c j b) (statement u d) =
    if charge t u k c d <=? f then Accept (DExecCross.same t u c d) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  assert (ok : core_supported ds (target t k c j b) = true).
  { unfold target. cbn [core_supported].
    rewrite (ArrowReader.read_supported (DLeafDecl.family_read t) ds),
      (ArrowReader.read_supported (index_read k c) ds),
      (ArrowReader.read_supported (major_read j b) ds). reflexivity. }
  unfold defeq. rewrite ok,(ArrowReader.read_supported (DLeafDecl.header_read u d) ds).
  exact (cross t u k c j b d (S f)).
Qed.

Lemma compare t k c j b d f :
  conv f (target t k c j b) (statement t d) =
  if cost t k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof. now rewrite cross,diagonal,self. Qed.

Theorem public t k c j b d f :
  defeq f ds [] empty_context (target t k c j b) (statement t d) =
    if cost t k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof. now rewrite different_headers,diagonal,self. Qed.

Print Assumptions self.
Print Assumptions self_fee.
Print Assumptions diagonal.
Print Assumptions cross.
Print Assumptions different_headers.
Print Assumptions bound.
Print Assumptions small_tree.
Print Assumptions small_call.
Print Assumptions small_cmp.
Print Assumptions compare.
Print Assumptions public.
