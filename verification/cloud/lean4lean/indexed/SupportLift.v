(** Each enabled coordinate needs only one probe to recover its full
    charge. The first answer on this support supplies the probe height. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SupportCost SupportBoard SupportSample.

Definition boost U s i c :=
  map (fun j => if i =? j then S c else nth j s 0) (seq 0 U).

Lemma amount U s i c j : j < U ->
  nth j (boost U s i c) 0 = if i =? j then S c else nth j s 0.
Proof.
  intro lt. unfold boost. set (f := fun j => if i =? j then S c else nth j s 0).
  assert (a : j < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption. reflexivity.
Qed.

Lemma remains U s i c : face U s s -> 0 < nth i s 0 ->
  face U s (boost U s i c).
Proof.
  intros p pos j lt. rewrite amount by assumption. specialize (p j lt).
  destruct (Nat.eqb_spec i j);[subst|];lia.
Qed.

Theorem learn_charge U s i e : face U s s -> vlevel_wf U e -> i < U -> 0 < nth i s 0 ->
  val (boost U s i (val s e)) e - val s e = charge s i e.
Proof.
  intros p wf inside pos. set (xs := boost U s i (val s e)).
  pose proof (@remains U s i (val s e) p pos) as f. fold xs in f.
  pose proof (@lower U s xs i e f wf) as lo.
  unfold xs in lo. rewrite amount,Nat.eqb_refl in lo by assumption. fold xs in lo.
  destruct (lt_dec (val s e) (val xs e)) as [gt|small];[|lia].
  destruct (active f wf gt) as (j & live & seen & pay & win).
  unfold xs in win. rewrite amount in win by assumption. fold xs in win.
  pose proof (@ceiling_charge U s j e p live seen wf). specialize (p j live).
  destruct (Nat.eqb_spec i j);[subst|];lia.
Qed.

Definition indices U s := filter (fun i => 0 <? nth i s 0) (seq 0 U).

Definition signature U s e :=
  (val s e, map (fun i => (i, val (boost U s i (val s e)) e - val s e)) (indices U s)).

Definition report U s e :=
  (val s e, map (fun i => (i,charge s i e)) (indices U s)).

Lemma enabled U s i : In i (indices U s) <-> i < U /\ 0 < nth i s 0.
Proof. unfold indices. rewrite filter_In,in_seq,Nat.ltb_lt. lia. Qed.

Theorem identify U s e : face U s s -> vlevel_wf U e ->
  signature U s e = report U s e.
Proof.
  intros p wf. unfold signature,report. f_equal. apply map_ext_in.
  intros i m. apply enabled in m as [lt pos]. f_equal. now apply learn_charge.
Qed.

Definition data := (nat * list (nat*nat))%type.
Definition term xs (ic:nat*nat) :=
  if snd ic =? 0 then 0 else nth (fst ic) xs 0 + snd ic - 1.
Definition evaluate xs (r:data) := fold_right Nat.max (fst r) (map (term xs) (snd r)).

Lemma greatest l c y :
  fold_right Nat.max c l <= y <-> c <= y /\ forall x, In x l -> x <= y.
Proof.
  induction l as [|a l ih];cbn;[tauto|].
  rewrite Nat.max_lub_iff,ih. firstorder (subst;auto).
Qed.

Lemma replay U s e xs : face U s xs -> vlevel_wf U e ->
  evaluate xs (report U s e) = val xs e.
Proof.
  intros p wf. unfold evaluate,report. cbn [fst snd]. apply Nat.le_antisymm.
  - apply greatest. split;[exact (minimum p wf)|].
    intros x m. apply in_map_iff in m as [a [<- m]]. apply in_map_iff in m as [i [<- m]].
    unfold term. cbn [fst snd]. pose proof (@lower U s xs i e p wf).
    destruct (Nat.eqb_spec (charge s i e) 0);lia.
  - set (l := map (term xs) (map (fun i => (i,charge s i e)) (indices U s))).
    pose proof (proj1 (greatest l (val s e) _) (Nat.le_refl _)) as le.
    destruct le as [le all]. destruct (lt_dec (val s e) (val xs e)) as [gt|small];[|lia].
    destruct (active p wf gt) as (i & inside & pos & paid & win).
    assert (m : In i (indices U s)) by (apply enabled;auto).
    specialize (all _ (in_map (term xs) _ _ (in_map (fun j => (j,charge s j e)) _ _ m))).
    unfold term in all. cbn [fst snd] in all. destruct (Nat.eqb_spec (charge s i e) 0);lia.
Qed.

Print Assumptions amount.
Print Assumptions remains.
Print Assumptions learn_charge.
Print Assumptions enabled.
Print Assumptions identify.
Print Assumptions greatest.
Print Assumptions replay.
