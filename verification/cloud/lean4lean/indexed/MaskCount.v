(** Counting supports that contain a designated inactive coordinate
    and meet a chosen set of active coordinates. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition inactive (U:nat) (on:nat -> bool) :=
  length (filter (fun i => negb (on i)) (seq 0 U)).
Definition any (U:nat) (on:nat -> bool) (xs:list nat) :=
  existsb (fun j => on j && (0 <? atn xs j)) (seq 0 U).

Definition shift (on:nat -> bool) j := on (S j).

Lemma inactive_step U on :
  inactive (S U) on = if on 0 then inactive U (shift on) else S (inactive U (shift on)).
Proof.
  unfold inactive,shift. cbn [seq filter]. rewrite <- seq_shift.
  assert (h : forall ns, filter (fun j => negb (on j)) (map S ns) =
                        map S (filter (fun j => negb (on (S j))) ns)).
  { induction ns as [|a ns ih];[reflexivity|]. cbn [map filter].
    rewrite ih. destruct (on (S a));reflexivity. }
  rewrite h. destruct (on 0);cbn [length negb];now rewrite length_map.
Qed.

Lemma any_step U on a xs :
  any (S U) on (a::xs) = (on 0 && (0 <? a) || any U (shift on) xs).
Proof.
  unfold any,shift. cbn [seq existsb]. rewrite <- seq_shift.
  f_equal. induction (seq 0 U);[reflexivity|].
  cbn [map existsb]. now rewrite IHl.
Qed.

Definition many U p := length (filter p (grid U 1)).

Lemma halves U p : many (S U) p =
  many U (fun xs => p (0::xs)) + many U (fun xs => p (1::xs)).
Proof.
  unfold many. cbn [grid seq flat_map]. rewrite app_nil_r,filter_app,length_app.
  induction (grid U 1) as [|ys tail ih];[reflexivity|].
  cbn [map filter]. destruct (p (0::ys)),(p (1::ys));cbn [length];lia.
Qed.

Lemma same U p q : (forall xs, p xs = q xs) -> many U p = many U q.
Proof.
  intro eq. unfold many. induction (grid U 1) as [|xs tail ih];[reflexivity|].
  cbn [filter]. rewrite eq. destruct (q xs);cbn [length];congruence.
Qed.

Lemma none U : many U (fun _ => false) = 0.
Proof.
  unfold many. induction (grid U 1);auto.
Qed.

Lemma avoid U on : many U (fun xs => negb (any U on xs)) = 2^(inactive U on).
Proof.
  revert on. induction U as [|U ih];intro on;[reflexivity|].
  rewrite halves,inactive_step. destruct (on 0) eqn:o.
  - rewrite <- ih. rewrite (same U (q:=fun _ => false)
        (p:=fun xs => negb (any (S U) on (1::xs)))) by (intro;now rewrite any_step,o).
    rewrite none,Nat.add_0_r. apply same. intro. now rewrite any_step,o.
  - rewrite Nat.pow_succ_r',<-ih. cbn [Nat.mul]. rewrite Nat.add_0_r.
    f_equal;apply same;intro;now rewrite any_step,o.
Qed.

Definition missed U on i :=
  many U (fun xs => (0 <? atn xs i) && negb (any U on xs)).

Lemma missed_count U on i : i < U -> on i = false ->
  0 < inactive U on /\ missed U on i = 2^(inactive U on - 1).
Proof.
  revert on i. induction U as [|U ih];intros on [|i] lt off;try lia.
  - rewrite inactive_step,off. cbn [Nat.sub]. rewrite Nat.sub_0_r. split;[lia|].
    unfold missed. rewrite halves. rewrite <- avoid.
    change (many U (fun _ => false) + many U (fun xs => negb (any (S U) on (1::xs))) =
            many U (fun xs => negb (any U (shift on) xs))).
    rewrite none,Nat.add_0_l. apply same. intro. now rewrite any_step,off.
  - destruct (ih (shift on) i ltac:(lia) off) as [pos eq].
    rewrite inactive_step. split;[destruct (on 0);lia|].
    unfold missed. rewrite halves.
    assert (lhs : many U (fun xs => (0 <? atn (0::xs) (S i)) && negb (any (S U) on (0::xs))) =
                  missed U (shift on) i).
    { apply same. intro. rewrite any_step. destruct (on 0);reflexivity. }
    rewrite lhs. destruct (on 0) eqn:o.
    + rewrite (same U (q:=fun _ => false)
        (p:=fun xs => (0 <? atn (1::xs) (S i)) && negb (any (S U) on (1::xs))))
        by (intro;rewrite any_step,o;cbn [Nat.ltb Nat.leb andb orb negb];apply andb_false_r).
      now rewrite none,Nat.add_0_r.
    + assert (rhs : many U (fun xs => (0 <? atn (1::xs) (S i)) && negb (any (S U) on (1::xs))) =
                    missed U (shift on) i).
      { apply same. intro. now rewrite any_step,o. }
      rewrite rhs,eq. replace (S (inactive U (shift on)) - 1)
        with (S (inactive U (shift on) - 1)) by lia.
      rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma all_free U : inactive U (fun _ => false) = U.
Proof. induction U;[reflexivity|]. rewrite inactive_step. now f_equal. Qed.

Lemma split_count U on i :
  many U (fun xs => (0 <? atn xs i) && any U on xs) + missed U on i =
  missed U (fun _ => false) i.
Proof.
  assert (idle : forall xs, any U (fun _ => false) xs = false).
  { intro xs. unfold any. induction (seq 0 U);auto. }
  unfold missed,many. induction (grid U 1) as [|xs tail ih];[reflexivity|].
  cbn [filter]. rewrite idle.
  destruct (0 <? atn xs i),(any U on xs);cbn [negb andb length];lia.
Qed.

Theorem count U on i : i < U -> on i = false ->
  length (filter (fun xs => (0 <? atn xs i) && any U on xs) (grid U 1)) =
    2^(U-1) - 2^(inactive U on-1).
Proof.
  intros lt off. pose proof (split_count U on i) as eq.
  rewrite (proj2 (@missed_count U on i lt off)),(proj2 (@missed_count U (fun _ => false) i lt eq_refl)),
    all_free in eq. unfold many in eq. lia.
Qed.

Print Assumptions inactive_step.
Print Assumptions any_step.
Print Assumptions halves.
Print Assumptions same.
Print Assumptions none.
Print Assumptions avoid.
Print Assumptions missed_count.
Print Assumptions all_free.
Print Assumptions split_count.
Print Assumptions count.
