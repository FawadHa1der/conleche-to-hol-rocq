(** One binary table for the last affordable and first unaffordable
    counts at both WHNF round caps. The chain uses counts plus one.
    Only the selected entry varies between the four queries. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposeSwitch.
From Bridge Require Double.
From Count Require Spectrum Shared Limits.
From Live Require Arity Uniform.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition targets d :=
  In d [eager_whnf_rounds;Nat.pred eager_whnf_rounds;
        normal_whnf_rounds;Nat.pred normal_whnf_rounds].

Lemma weights n a b c d :
  Spectrum.jointly n (fun z=>In z [d;c;b;a]) <->
  Shared.together n (S a) (S b) (S c) (S d).
Proof.
  rewrite Spectrum.simultaneous. unfold Shared.together.
  split;intros (t & ch & size & ord & cover);exists t;
    (split;[assumption|];split;[assumption|];split;[assumption|]).
  - intros z mem. change (In z (map S [d;c;b;a])) in mem.
    apply in_map_iff in mem as (x & <- & hit). now apply cover.
  - intros z mem. apply cover. change (In (S z) (map S [d;c;b;a])). now apply in_map.
Qed.

Theorem raw n : Spectrum.jointly n targets <-> 26<=n.
Proof.
  unfold targets. rewrite weights. apply Shared.boundaries.
  - exact (@Limits.previous _ _ Limits.normal_cost eq_refl).
  - rewrite Nat2N.inj_succ,Limits.normal_cost. reflexivity.
  - exact (@Limits.previous _ _ Limits.eager_cost eq_refl).
  - rewrite Nat2N.inj_succ,Limits.eager_cost. reflexivity.
Qed.

Corollary lower f rs env :
  check_declarations f [] rs=Accept env -> Double.arity env 2 ->
  (forall d,targets d -> Spectrum.realizes env d) -> 26<=length env.
Proof.
  intros ok width all. apply raw. exists f,rs,env. auto.
Qed.

Lemma profile a b d : N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  In d [b;Nat.pred b;a;Nat.pred a] ->
  0<d /\ (a<=d /\ d<b <-> d=a \/ d=Nat.pred b).
Proof. intros normal eager [<-|[<-|[<-|[<-|[]]]]];lia. Qed.

Lemma positive d : targets d -> 0<d.
Proof. intro hit. exact (proj1 (@profile _ _ d Limits.normal_cost Limits.eager_cost hit)). Qed.

Theorem typed n : Uniform.uniformly 2 n targets <-> 26<=n.
Proof.
  rewrite Uniform.simultaneous,<-Arity.exact,Arity.binary,raw.
  split;[tauto|intro enough;split;[exact positive|exact enough]].
Qed.

(** Exactly the two inner queries have an eager result while every
    ordinary fuel fails. This conclusion holds at every annotation. *)
Theorem switches k gs j ds d b : targets d -> Uniform.instance k gs j ds d ->
  (ComposeSwitch.switches (table (D b) gs) empty_context (calls [j] (body (ident b))) <->
    d=normal_whnf_rounds \/ d=Nat.pred eager_whnf_rounds).
Proof.
  intros hit (_ & _ & _ & _ & _ & all).
  destruct (all b) as (_ & _ & _ & _ & _ & window).
  rewrite window. exact (proj2 (@profile _ _ d Limits.normal_cost Limits.eager_cost hit)).
Qed.

Print Assumptions weights.
Print Assumptions raw.
Print Assumptions lower.
Print Assumptions profile.
Print Assumptions positive.
Print Assumptions typed.
Print Assumptions switches.
