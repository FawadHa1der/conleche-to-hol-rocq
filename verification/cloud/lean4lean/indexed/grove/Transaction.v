(** Connect the arithmetic inventory to the outputs of the public
    declaration checker, query checker and WHNF method. A successful
    transaction uses the very environment returned by admission. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView.
From Least Require DoubleRun.
From Weave Require Pair PairCert Iter.
From Weave Require Import Witness.
From Grove Require Admit Eval Bound BoundCounts Profile.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition rows x := Pair.inputs b op b Iter.pass (top x).
Definition run x mode f y := exists e,check_declarations f [] (rows x)=Accept e /\
  check f e [] (ctx []) (Pair.query id) (paint b)=Accept tt /\
  whnf_method (checker_mode mode f e []) (ctx []) (Pair.query id)=Accept y.
Definition price x:=Nat.max (2+Profile.extra x) (Eval.depth x).

Lemma unique x f e : check_declarations f [] (rows x)=Accept e -> e=Eval.table x.
Proof.
  unfold rows. rewrite PairCert.public. intros (_&_&_&eq). exact eq.
Qed.

Theorem exact x mode f y :
  run x mode f y <-> Eval.rounds x<=whnf_round_limit mode /\ price x<=f /\ y=body id.
Proof.
  assert (view:run x mode f y <->
    Pair.executes b op b Iter.pass (top x) [] id f /\
    whnf_method (checker_mode mode f (Eval.table x) []) (ctx []) (Pair.query id)=Accept y).
  { unfold run,Pair.executes. split.
    - intros (e&ok&arg&yes). rewrite (@unique x f e ok) in yes. split;[now exists e|exact yes].
    - intros [(e&ok&arg) yes]. exists e. split;[assumption|].
      split;[assumption|]. now rewrite (@unique x f e ok). }
  rewrite view,Admit.exact,Eval.method. unfold price,Profile.extra. rewrite Nat.max_lub_iff.
  destruct (Nat.leb_spec (Eval.rounds x) (whnf_round_limit mode)),
    (Nat.leb_spec (Eval.depth x) f);cbn [andb];intuition congruence || lia.
Qed.

Definition succeeds x mode:=exists f y,run x mode f y.
Theorem fits x mode : succeeds x mode <-> Eval.rounds x<=whnf_round_limit mode.
Proof.
  split;[intros (f&y&yes);now apply exact in yes as [ok _]|].
  intro le. exists (price x),(body id). apply exact. auto.
Qed.

Definition separates x:= ~succeeds x NormalReduction /\ succeeds x EagerReduction.
Theorem boundary x : separates x <-> Bound.split x.
Proof.
  unfold separates,Bound.split. rewrite !fits,Nat.nle_gt. reflexivity.
Qed.

Theorem minimum x : separates x ->
  34<=DoubleRun.size (top x) /\ (DoubleRun.size (top x)=34 <-> x=winner).
Proof. rewrite boundary,Admit.linear. apply Bound.minimum. Qed.

Theorem tiny x : DoubleRun.size (top x)<=34 ->
  (separates x <-> x=winner) /\
  (~succeeds x EagerReduction <-> In x BoundCounts.eight).
Proof.
  rewrite Admit.linear. intro small. rewrite boundary,fits,Nat.nle_gt.
  exact (conj (Bound.exact x small) (BoundCounts.overflow x small)).
Qed.

Theorem winner_exact f y : run winner EagerReduction f y <-> 17<=f /\ y=body id.
Proof.
  rewrite exact.
  assert (cost:price winner=17) by reflexivity.
  assert (enough:Eval.rounds winner<=whnf_round_limit EagerReduction).
  { pose proof (proj2 (Bound.exact winner (le_n 34)) eq_refl) as range. exact (proj2 range). }
  rewrite cost. tauto.
Qed.

Print Assumptions unique.
Print Assumptions exact.
Print Assumptions fits.
Print Assumptions boundary.
Print Assumptions minimum.
Print Assumptions tiny.
Print Assumptions winner_exact.
