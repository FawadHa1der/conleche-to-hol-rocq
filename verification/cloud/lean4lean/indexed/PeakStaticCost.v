(** Fixed and adaptive costs at the smallest positive marker width.
    Testing the signal first determines which of two checks remains. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Unbounded StratClosed HiddenModel PeakStatic PeakStaticTwo.
From Joint Require GuardBudget GuardLimit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation yes u := (collapsed (game 1 0 u)).
Local Abbreviation m := (VLParam 0).
Local Abbreviation t := (VLParam 1).
Local Abbreviation capped := (VLIMax (strat_numeral 3) m).

Definition works qs (read:list nat->bool) :=
  forall u, vlevel_wf 2 u -> (read (answer qs u)=true <-> yes u).

Lemma separates qs read u v : works qs read -> vlevel_wf 2 u -> vlevel_wf 2 v ->
  yes u -> ~yes v -> exists xs, In xs qs /\ val xs u<>val xs v.
Proof.
  intros test wu wv a b.
  assert (diff : answer qs u<>answer qs v).
  { intro eq. apply b,(test _ wv). rewrite <-eq. now apply (test _ wu). }
  clear test. induction qs as [|xs qs ih];[exfalso;apply diff;reflexivity|].
  destruct (Nat.eq_dec (val xs u) (val xs v)) as [eq|ne].
  - assert (neq : answer qs u<>answer qs v).
    { intro same. apply diff. unfold answer in *. cbn [map]. now rewrite eq,same. }
    destruct (ih neq) as [ys [inset hit]]. exists ys. split;[now right|assumption].
  - exists xs. split;[now left|assumption].
Qed.

(** Three types of disagreement, pairwise disjoint. *)
Theorem fixed_lower qs read : works qs read -> 3<=length qs.
Proof.
  intro test.
  assert (a : yes capped) by (apply (proj2 (@three capped ltac:(repeat split;cbn;lia)));cbn;intuition lia).
  assert (b : yes t) by (apply (proj2 (@three t ltac:(repeat split;cbn;lia)));cbn;intuition lia).
  destruct (@separates qs read capped (VLMax (VLSucc VLZero) capped) test
    ltac:(repeat split;cbn;lia) ltac:(repeat split;cbn;lia) a
    ltac:(rewrite three by (repeat split;cbn;lia);cbn;intuition lia)) as (x & mx & dx).
  destruct (@separates qs read t (VLMax t (VLIMax (strat_numeral 4) m)) test
    ltac:(repeat split;cbn;lia) ltac:(repeat split;cbn;lia) b
    ltac:(rewrite three by (repeat split;cbn;lia);cbn;intuition lia)) as (y & my & dy).
  destruct (@separates qs read capped (VLIMax (VLMax (strat_numeral 3) t) m) test
    ltac:(repeat split;cbn;lia) ltac:(repeat split;cbn;lia) a
    ltac:(rewrite three by (repeat split;cbn;lia);cbn;intuition lia)) as (z & mz & dz).
  cbn [vlevel_eval] in dx,dy,dz. rewrite !strat_numeral_eval in dx,dy,dz.
  unfold vlevel_imax_nat in dx,dy,dz.
  assert (xy : x<>y) by (intro eq;subst y;destruct (nth 0 x 0);lia).
  assert (xz : x<>z) by (intro eq;subst z;destruct (nth 0 x 0);lia).
  assert (yz : y<>z) by (intro eq;subst z;destruct (nth 0 y 0);lia).
  assert (nd : NoDup [x;y;z]) by (repeat constructor;cbn [In];intuition).
  apply (NoDup_incl_length nd). intros p [<-|[<-|[<-|[]]]];assumption.
Qed.

Theorem fixed_optimum n :
  (exists qs read, length qs=n /\ works qs read) <-> 3<=n.
Proof.
  split;[intros (qs & read & <- & ok);now apply (@fixed_lower qs read)|].
  intro le. exists ([[];[1];[1;4]] ++ repeat [] (n-3)), (fun xs =>
    match xs with
    | x::y::z::_ => (x=?0) && (y<=?3) && ((y=?0) || (z<?4))
    | _ => false
    end).
  split;[rewrite length_app,repeat_length;cbn [length];lia|].
  intros u wf. rewrite (three wf). cbn [answer map app].
  rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Nat.leb_le,Nat.ltb_lt. tauto.
Qed.

(** If the signal payment is small, the unit payment is small as
    well. Otherwise the unit payment itself must vanish, which
    forces the origin payment to vanish too. *)
Definition first_signal : machine 2 :=
  query [1;4] (fun y => query (if y<?4 then [] else [1]) (fun z => stop (z=?0))).

Lemma two u : vlevel_wf 2 u -> (run first_signal u=true <-> yes u).
Proof.
  intro wf. rewrite (three wf). cbn [first_signal run]. rewrite Nat.eqb_eq.
  assert (small : val [1] u<=val [1;4] u).
  { apply GuardLimit.monotone. intros [|[|[|i]]];cbn;lia. }
  assert (low : val [] u<=val [1] u).
  { apply GuardLimit.monotone. intros [|i];cbn;lia. }
  destruct (Nat.ltb_spec (val [1;4] u) 4);lia.
Qed.

Lemma static_one n (a:machine n) : n<=1 ->
  exists qs read, length qs=n /\ forall u, read (answer qs u)=run a u.
Proof.
  intro le. destruct a as [b|n xs next].
  - exists [],(fun _ => b). now split.
  - exists [xs],(fun ys => run (next (hd 0 ys)) VLZero).
    split;[cbn;lia|]. intro u. cbn [run answer map hd].
    apply GuardBudget.constant. lia.
Qed.

Theorem adaptive_optimum n :
  (exists a:machine n, forall u, vlevel_wf 2 u ->
    (run a u=true <-> yes u)) <-> 2<=n.
Proof.
  split.
  - intros [a ok]. destruct (le_dec 2 n);[assumption|].
    destruct (@static_one n a ltac:(lia)) as (qs & read & len & eq).
    assert (good : works qs read) by (intros u wf;rewrite eq;now apply ok).
    pose proof (@fixed_lower qs read good). lia.
  - intro le. induction le as [|n len [a ok]].
    + exists first_signal. exact two.
    + exists (query [] (fun _=>a)). exact ok.
Qed.

Print Assumptions separates.
Print Assumptions fixed_lower.
Print Assumptions fixed_optimum.
Print Assumptions two.
Print Assumptions static_one.
Print Assumptions adaptive_optimum.
