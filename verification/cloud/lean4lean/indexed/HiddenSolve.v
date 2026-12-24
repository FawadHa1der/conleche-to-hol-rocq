(** Jointly optimal number and height of adaptive evaluations.
    With at least two parameters the depth dependence stops at two. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import HiddenUpper HiddenExact HiddenCount HiddenBoard HiddenCap
  HiddenShift HiddenExtra.

Definition calls U d := match d with 0 => S U | 1 => U+2 | _ => U+3 end.

Theorem necessary U d n (t:machine n) :
  2 <= U -> solves_at U d t -> calls U d <= n.
Proof.
  intros two ok. destruct d as [|d].
  - apply (HiddenExact.necessary two (t:=t)). intros v wf z. apply ok;auto;lia.
  - assert (le : calls U (S d) <= U+3) by (destruct d;unfold calls;lia).
    apply (@HiddenCount.lower U (S d) n t (F U) (competitor U) (calls U (S d)) ok).
    + destruct (@F_spec U two) as (wf & dep & yes). split;[exact wf|]. split;[lia|exact yes].
    + intros [|[|i]] small;cbn [competitor].
      * destruct (@origin_spec U two) as (wf & dep & no). split;[exact wf|]. split;[lia|exact no].
      * destruct (@pair_spec U two) as (wf & dep & no). split;[exact wf|]. split;[lia|exact no].
      * destruct (Nat.ltb_spec i U).
        -- destruct (@Mi_spec U i two H) as (wf & dep & no). split;[exact wf|]. split;auto;lia.
        -- destruct (@unit_spec U two) as (wf & dep & no). split;[exact wf|].
           split;[destruct d;cbn [calls] in small;lia|exact no].
    + intros i j xs a b x y. exact (@disjoint U i j xs ltac:(lia) ltac:(lia)
        (@locate U i xs two x) (@locate U j xs two y)).
Qed.

Fixpoint gather (d U n:nat) (f:list nat -> machine n) : machine (U+n) :=
  match U as u return machine (u+n) with
  | 0 => f []
  | S k => query (ray k (HiddenBoard.high d)) (fun x => @gather d k n (fun rs => f (rs ++ [x])))
  end.

Lemma inputs d U n v : forall f:list nat -> machine n,
  run (gather d U f) v = run (f (answers d U v)) v.
Proof.
  induction U as [|k ih];intro f;[reflexivity|].
  cbn [gather run]. rewrite ih. unfold answers at 2. rewrite seq_S,map_app,Nat.add_0_l. reflexivity.
Qed.

Definition once rs : machine 2 :=
  query [] (fun z => let c := Nat.min 1 z in
    query (prepare 1 c (S c) rs) (fun r => stop (r <=? S c))).
Definition twice d rs : machine 3 :=
  query [] (fun z => let c := Nat.min d z in
    query (prepare d c c rs) (fun x =>
      query (prepare d c (S c) rs) (fun y =>
        stop ((x <=? c) && (y <=? S c))))).

Fixpoint limited h n (t:machine n) :=
  match t with
  | stop _ => True
  | query xs next => Forall (fun x => x <= h) xs /\ forall r, limited h (next r)
  end.

Lemma gather_bound d U n : forall f:list nat -> machine n,
  (forall rs, limited (S (S d)) (f rs)) -> limited (S (S d)) (gather d U f).
Proof.
  induction U as [|k ih];intros f safe;[apply safe|]. cbn [gather limited]. split.
  - unfold ray,HiddenBoard.high. apply Forall_app. split.
    + apply Forall_forall. intros x r. apply repeat_spec in r;lia.
    + constructor;[lia|constructor].
  - intro x. apply ih. intro rs;apply safe.
Qed.

Lemma depth_zero n (t:machine n) : HiddenUpper.bounded t -> limited 2 t.
Proof.
  induction t as [b|n xs next ih];[exact (fun _ => I)|].
  intros [c go]. split;[exact c|]. intro x;apply ih,go.
Qed.

Theorem sufficient U d :
  exists t:machine (calls U d), limited (d+2) t /\ solves_at U d t.
Proof.
  replace (d+2) with (S (S d)) by lia.
  destruct d as [|[|k]].
  - exists (probe U []). split.
    + apply depth_zero,small. constructor.
    + intros v wf dep. exact (@HiddenUpper.upper U v wf ltac:(lia)).
  - exists (gather 1 U once). split.
    + apply gather_bound. intros rs. split;[constructor|]. intro z. split.
      * apply (@prepare_bound 1 _ _ rs);lia.
      * intros;exact I.
    + intros v wf dep. etransitivity;[exact (@inputs 1 U 2 v once)|]. unfold once. cbn [run].
      rewrite Nat.min_r by (pose proof (at_origin v);lia).
      exact (@one_test U v wf dep).
  - set (d := S (S k)). exists (gather d U (twice d)). split.
    + apply gather_bound. intros rs. split;[constructor|]. intro z. split.
      * apply (@prepare_bound d _ _ rs);lia.
      * intro x. split;[apply (@prepare_bound d _ _ rs);lia|intros;exact I].
    + intros v wf dep. etransitivity;[exact (@inputs d U 3 v (twice d))|]. unfold twice. cbn [run].
      rewrite Nat.min_r by (pose proof (at_origin v);unfold d;lia).
      exact (@two_tests U v d dep).
Qed.

Print Assumptions necessary.
Print Assumptions inputs.
Print Assumptions gather_bound.
Print Assumptions depth_zero.
Print Assumptions sufficient.

Lemma asks h n (t:machine n) : limited h t -> forall v xs,
  In xs (transcript t v) -> forall i, nth i xs 0 <= h.
Proof.
  induction t as [b|n ys next ih];[intros _ v xs bad;inversion bad|].
  intros [cap sub] v xs [<-|m] i.
  - revert i. clear -cap. induction cap;intros [|i];cbn;auto with arith.
  - exact (ih _ (sub _) v xs m i).
Qed.

Lemma relax h k n (t:machine n) : limited h t -> h <= k -> limited k t.
Proof.
  induction t as [b|n xs next ih];[auto|]. intros [cap sub] le. split.
  - induction cap;constructor;auto;lia.
  - intro r;now apply ih.
Qed.

Theorem spectrum U d n h : 2 <= U ->
  ((exists t:machine n, limited h t /\ solves_at U d t) <->
    calls U d <= n /\ d+2 <= h).
Proof.
  intro two. split.
  - intros [t [cap ok]]. split;[exact (necessary two ok)|].
    destruct (@HiddenCap.needed U d n t two ok 0 ltac:(lia)) as (v & xs & _ & _ & _ & m & big).
    pose proof (asks cap m 0). lia.
  - intros [le tall]. induction le as [|n le ih].
    + destruct (sufficient U d) as [t [small ok]].
      exists t. exact (conj (relax small tall) ok).
    + destruct ih as [t [cap ok]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact ok].
Qed.

Print Assumptions asks.
Print Assumptions relax.
Print Assumptions spectrum.
