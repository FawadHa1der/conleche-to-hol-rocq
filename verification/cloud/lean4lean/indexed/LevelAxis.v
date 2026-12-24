(** Test each zero pattern with its least values and one large
    positive coordinate at a time. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition bits U ys := In ys (grid U 1).

Lemma least U xs : exists ys, bits U ys /\ mask U xs ys.
Proof.
  assert (b : Forall (fun z => z <= 1) (map (clip 0) xs)).
  { apply Forall_forall. intros z h. apply in_map_iff in h as [i [<- _]]. unfold clip;lia. }
  destruct (on_grid U b) as [ys [ok same]]. exists ys. split;[exact ok|].
  intros i hi. unfold atn. rewrite same by assumption. rewrite map_zero by reflexivity.
  unfold clip;lia.
Qed.

Lemma bit U ys i : bits U ys -> atn ys i <= 1.
Proof.
  unfold bits. revert ys i. induction U as [|U ih];intros ys i p.
  - destruct p as [<-|[]]. destruct i;exact (Nat.le_0_l _).
  - cbn [grid] in p. apply in_flat_map in p as [j [x y]].
    apply in_seq in x. apply in_map_iff in y as [a [<- h]].
    destruct i;[change (j <= 1);lia|exact (ih _ _ h)].
Qed.

Lemma minimum U ys xs e : bits U ys -> mask U xs ys -> vlevel_wf U e ->
  vlevel_eval ys e <= vlevel_eval xs e /\ vlevel_eval ys e <= S (depth e).
Proof.
  intros b m wf. destruct (winner ys wf) as [[cap low]|(i & t & k & pos & cap & eq & low)].
  - split;[exact (low _ (reverse m))|lia].
  - specialize (low _ (reverse m)). specialize (m i k). pose proof (bit i b). lia.
Qed.

Fixpoint set_at i h (xs:list nat) :=
  match xs with
  | [] => []
  | a::rest => match i with 0 => h::rest | S j => a::set_at j h rest end
  end.

Lemma look i h xs j : 0 < atn xs i ->
  atn (set_at i h xs) j = if j =? i then h else atn xs j.
Proof.
  unfold atn. revert xs j. induction i;intros [|a xs] [|j] p;cbn in *;try lia;auto.
Qed.

Lemma axes U i h ys : 0 < atn ys i -> 0 < h -> mask U ys (set_at i h ys).
Proof.
  intros pos high j _. rewrite look by assumption. destruct (Nat.eqb_spec j i);subst;lia.
Qed.

Section Axis.
Context {U:nat} {e:VLevel} (wf:vlevel_wf U e) {ys:list nat} {i:nat} (pos:0 < atn ys i).

Lemma along h : 0 < h ->
  vlevel_eval (set_at i h ys) e <= vlevel_eval ys e \/
  exists t, t <= depth e /\ vlevel_eval (set_at i h ys) e = h+t /\
    forall xs, mask U ys xs -> atn xs i + t <= vlevel_eval xs e.
Proof.
  intro high. pose proof (@axes U i h ys pos high) as m.
  destruct (winner (set_at i h ys) wf) as [[_ low]|(j & t & k & _ & cap & eq & low)].
  - left. exact (low _ (reverse m)).
  - rewrite look in eq by assumption. destruct (Nat.eqb_spec j i) as [->|diff].
    + right. exists t. split;[exact cap|]. split;[exact eq|].
      intros xs a. exact (low _ (chain (reverse m) a)).
    + left. rewrite eq. exact (low _ (reverse m)).
Qed.

Lemma project h xs : 0 < h -> mask U ys xs ->
  vlevel_eval (set_at i h ys) e <= vlevel_eval ys e \/
  vlevel_eval (set_at i h ys) e + atn xs i <= h + vlevel_eval xs e.
Proof.
  intros high m. destruct (along high) as [low|(t & _ & eq & le)].
  - now left.
  - right. specialize (le _ m). lia.
Qed.
End Axis.

Print Assumptions least.
Print Assumptions bit.
Print Assumptions minimum.
Print Assumptions look.
Print Assumptions axes.
Print Assumptions along.
Print Assumptions project.
