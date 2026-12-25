(** A single closed typed family witnesses policy disagreement as
    soon as the peak reaches the ordinary limit, even when the peak
    already exceeds the eager limit. Reduce the number of copies at
    the first crossing, then pad to the requested table size. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows ArrowMachine BottomView BottomSelf SeedTower ComposeTable.
From Joint Require ComposeSwitch.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Double.
From Count Require Limits Cliff.
From Live Require Import Gates.
From Live Require Second Arity Uniform.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition separates k n :=
  exists f rs env x ds g t,
    check_declarations f [] rs=Accept env /\ length env=n /\ Double.arity env k /\
    decide env [x]=Some (ds,[]) /\ program g (body t) /\
    ComposeSwitch.switches env g (wrap [x] (body t)).

Definition typed k n :=
  exists gs j ds d,length gs=n /\ Uniform.instance k gs j ds d /\
    forall b, ComposeSwitch.switches (table (D b) gs) empty_context
      (calls [j] (body (ident b))).

Lemma lower k n : separates k n -> normal_whnf_rounds<=Second.cap k n.
Proof.
  intros (f & rs & env & x & ds & g & t & ok & size & width & hit & pg & switches).
  apply (@Cliff.difference _ _ _ _ _ hit pg) in switches as [large _].
  assert (fit:fits k n (eq (length ds))).
  { apply Arity.exact. exists f,rs,env. split;[assumption|]. split;[assumption|].
    split;[assumption|]. intros d <-. exists x,ds,[]. auto. }
  destruct fit as (s & ch & len & seen).
  exact (Nat.le_trans _ _ _ large (@Second.ceiling k s ch n len _ (seen _ eq_refl))).
Qed.

Lemma copies k a b : b<a -> a<=S (k*b) ->
  exists j,j<=k /\ a<=S (j*b) /\ S (j*b)<2*a.
Proof.
  intro lt. induction k as [|k ih];intro hi.
  - exists 0. cbn [Nat.mul] in *. lia.
  - destruct (le_dec a (S (k*b))) as [before|after].
    + destruct (ih before) as (j & le & bounds). exists j. split;[lia|assumption].
    + exists (S k). rewrite Nat.mul_succ_l in hi|-*. lia.
Qed.

(** Every positive threshold below or at the maximum has a reachable
    count less than twice the threshold. No arity restriction. *)
Theorem crossing k n a : 0<a -> a<=Second.cap k n ->
  exists d,a<=d /\ d<2*a /\ fits k n (eq d).
Proof.
  intro pos. induction n as [|n ih];intro hi.
  - change (a<=0) in hi. lia.
  - destruct (le_dec a (Second.cap k n)) as [before|after].
    + destruct (ih before) as (d & lo & up & t & good & size & all).
      exists d. split;[assumption|]. split;[assumption|].
      exists t. split;[assumption|]. split;[lia|assumption].
    + rewrite Second.succ in hi.
      destruct (@copies k a (Second.cap k n) ltac:(lia) hi) as (j & le & lo & up).
      destruct (Second.powers k n) as (t & good & size & hit).
      exists (S (j*Second.cap k n)). split;[assumption|]. split;[assumption|].
      exists (S (j*Second.cap k n)::t). split.
      * rewrite <-Second.copies. apply gate;[assumption|now rewrite repeat_length|].
        intros x mem. apply repeat_spec in mem. now subst x.
      * split;[cbn [length];lia|]. intros d <-. now left.
Qed.

Lemma limits : 0<normal_whnf_rounds /\ 2*normal_whnf_rounds<=eager_whnf_rounds.
Proof. pose proof Limits.normal_cost. pose proof Limits.eager_cost. lia. Qed.

Lemma witness k n : normal_whnf_rounds<=Second.cap k n -> typed k n.
Proof.
  intro bound. destruct limits as [pos gap].
  destruct (@crossing k n _ pos bound) as (d & lo & up & fit).
  assert (family:Uniform.uniformly k n (eq d)).
  { apply Uniform.simultaneous. split;[intros z <-;lia|exact fit]. }
  destruct family as (gs & size & _ & _ & all).
  destruct (all _ eq_refl) as (j & ds & yes).
  exists gs,j,ds,d. split;[assumption|]. split;[assumption|].
  intros b. destruct yes as (_ & _ & _ & _ & _ & every).
  destruct (every b) as (_ & _ & _ & _ & _ & test). apply test.
  split;[assumption|exact (Nat.lt_le_trans _ _ _ up gap)].
Qed.

Lemma forget_types k n : typed k n -> separates k n.
Proof.
  intros (gs & j & ds & d & size & (_ & _ & _ & _ & [batch _] & all) & yes).
  destruct (all (leaf 0)) as (width & hit & _).
  exists 2,(inputs (D (leaf 0)) gs),(table (D (leaf 0)) gs),(index j),ds,
    empty_context,(ident (leaf 0)). split;[exact batch|].
  split;[now rewrite length_table|]. split;[exact width|].
  split;[exact hit|]. split;[apply ComposeSwitch.local_identity|exact (yes (leaf 0))].
Qed.

Theorem minimum k n :
  (separates k n <-> normal_whnf_rounds<=Second.cap k n) /\
  (typed k n <-> normal_whnf_rounds<=Second.cap k n).
Proof. split;split;auto using lower,witness,forget_types. Qed.

Print Assumptions lower.
Print Assumptions copies.
Print Assumptions crossing.
Print Assumptions limits.
Print Assumptions witness.
Print Assumptions forget_types.
Print Assumptions minimum.
