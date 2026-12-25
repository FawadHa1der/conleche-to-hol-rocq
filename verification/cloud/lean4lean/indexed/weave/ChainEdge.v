(** The exact round cutoff with two publicly admitted definitions.
    An outer probe pushes a real operand. Every use of the same
    identity row carries it along until the terminal local batch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple.
From Live Require Twins.
From Zeta Require LetCases.
From Least Require Compute.
From Weave Require Pair PairCert FrameCost Chain ChainRun.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition env:=Pair.rows op op b (var 0) test.
Definition frames k:=Chain.make Twins.c op b xs::repeat (Chain.make Twins.z op op []) k.
Definition probe k:=Chain.query (frames k) Twins.z direct.
Definition residual:=FrameCost.term op (var 0) direct xs.

Lemma identity : Arrows.typed (DLeafSimple.compatible bit) [op] (var 0) op.
Proof. apply Arrows.lookup. reflexivity. Qed.

Theorem admitted f :
  check_declarations f [] (Pair.inputs op op b (var 0) test)=Accept env <-> 2<=f.
Proof.
  rewrite PairCert.public. assert (cost:Pair.bill op op b (var 0) test=2) by (vm_compute;reflexivity).
  rewrite cost. split;[tauto|intro le]. exact (conj le (conj identity (conj (@outer test (or_introl eq_refl)) eq_refl))).
Qed.

Lemma ready k : Forall (Chain.installed env) (frames k) /\ Forall Chain.closed (frames k).
Proof.
  unfold frames. split.
  - constructor;[reflexivity|]. induction k;constructor;[reflexivity|assumption].
  - constructor;[exact closed|]. induction k;constructor;[constructor|assumption].
Qed.

Lemma pending k : Chain.pending (frames k)=xs.
Proof.
  unfold frames. rewrite Chain.push.
  assert (nil:Chain.pending (repeat (Chain.make Twins.z op op []) k)=[]).
  { induction k as [|k ih];[reflexivity|]. cbn [repeat]. now rewrite Chain.push,ih. }
  now rewrite nil.
Qed.

Lemma evaluate f : whnf f [] [] empty_context (body residual)=
    if 3<=?f then Accept (body id) else Decline OutOfFuel.
Proof.
  assert (input:Arrows.typed (DLeafSimple.compatible bit) [] direct op)
    by (apply introT,Arrows.lookup;reflexivity).
  pose proof (@FrameCost.curve [] op op b (var 0) direct xs identity
    (@outer test (or_introl eq_refl)) input closed [] [] f) as eq.
  change (ctx []) with empty_context in eq. fold residual in eq.
  assert (out:Compute.need [] residual=3 /\ Compute.output [] residual=body id) by (vm_compute;auto).
  now rewrite eq,(proj1 out),(proj2 out).
Qed.

Theorem exact mode k f :
  whnf_method (checker_mode mode f env []) empty_context (probe k)=
    if (S (S (S k))<=?whnf_round_limit mode) && (3<=?f)
    then Accept (body id) else Decline OutOfFuel.
Proof.
  assert (sg:slots empty_context 0) by (intros i lt;lia).
  destruct (ready k) as [rows all]. unfold probe.
  rewrite (@ChainRun.method mode env [] empty_context Twins.z op op (var 0) direct
    (frames k) 0 f [] [] eq_refl rows all sg ltac:(cbn;lia) ltac:(cbn;lia)),pending.
  assert (size:length (frames k)=S k) by (unfold frames;cbn [length];now rewrite repeat_length).
  rewrite size. fold residual. rewrite evaluate.
  change (ChainRun.depth (frames k) f) with (3<=?f).
  now destruct (3<=?f),(_<=?_).
Qed.

Theorem edge mode :
  exists k,whnf_round_limit mode=S (S (S k)) /\
    whnf_method (checker_mode mode 3 env []) empty_context (probe k)=Accept (body id) /\
    forall f,whnf_method (checker_mode mode f env []) empty_context (probe (S k))=Decline OutOfFuel.
Proof.
  destruct (LetCases.enough mode) as [k lim]. exists k. split;[assumption|]. split.
  - now rewrite exact,lim,Nat.leb_refl.
  - intro f. rewrite exact,lim. now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
Qed.

Print Assumptions identity.
Print Assumptions admitted.
Print Assumptions ready.
Print Assumptions pending.
Print Assumptions evaluate.
Print Assumptions exact.
Print Assumptions edge.
