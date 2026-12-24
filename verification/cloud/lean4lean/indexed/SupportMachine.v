(** A decision tree for any Boolean question about one row's table.
    The tree knows U and the input expression, never the output syntax. *)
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
From Joint Require Import HiddenModel HiddenCount SupportCost SupportBoard
  SupportSample SupportSpectrum.

Fixpoint gather U u (ss:list (list nat)) : (list sample -> bool) -> machine (length ss * 2) :=
  match ss as ts return (list sample -> bool) -> machine (length ts * 2) with
  | [] => fun k => stop (k [])
  | s::rest => fun k =>
    let c := val s u in
    query s (fun h => query (board U s u (Nat.max c h) h)
      (fun y => gather U u rest (fun qs => k (snapshot c h y::qs))))
  end.

Lemma answers U u v ss : forall k, run (gather U u ss k) v =
  k (map (fun s => read U s u v) ss).
Proof.
  induction ss as [|s rest ih];intro k;[reflexivity|].
  cbn [gather run]. rewrite ih. reflexivity.
Qed.

Definition learn U u := gather U u (grid U 1).

Theorem cost U u : exists ask : (list sample -> bool) -> machine (2^U * 2),
  forall k v, run (ask k) v = k (row U u v).
Proof.
  rewrite <- count. exists (learn U u). intros. apply answers.
Qed.

Definition cap U u v :=
  let p := repeat 1 U in S (Nat.max (val p u) (val p v) + val p v).

Lemma small U s : In s (grid U 1) -> Forall (fun x => x <= 1) s.
Proof.
  revert s. induction U as [|U ih];intros s m.
  - destruct m as [<-|[]];constructor.
  - cbn [grid] in m. apply in_flat_map in m as [a [inside m]].
    apply in_map_iff in m as [t [<- m]]. constructor;[apply in_seq in inside;lia|auto].
Qed.

Lemma below U s v : In s (grid U 1) -> vlevel_wf U v ->
  val s v <= val (repeat 1 U) v.
Proof.
  intros m wf. apply (@ZeroFace.mono U v _ _ wf). intros i inside.
  pose proof (binary m inside) as a.
  replace (nth i (repeat 1 U) 0) with 1;[lia|].
  assert (b : i < length (repeat 1 U)) by now rewrite repeat_length.
  rewrite (nth_indep _ _ 1 b),nth_repeat. reflexivity.
Qed.

Lemma safe U u v ss : vlevel_wf U u -> vlevel_wf U v -> incl ss (grid U 1) ->
  forall k, Forall (fun x => Forall (fun i => i <= cap U u v) x)
    (transcript (gather U u ss k) v).
Proof.
  intros wu wv. induction ss as [|s rest ih];intros sub k;[constructor|].
  pose proof (sub s (or_introl eq_refl)) as m.
  cbn [gather transcript]. constructor.
  - eapply Forall_impl;[|exact (small m)]. unfold cap. cbn. intros;lia.
  - constructor.
    + eapply Forall_impl;[|apply height]. cbn. unfold cap.
      pose proof (below m wu). pose proof (below m wv). intros;lia.
    + apply ih. intros t r. apply sub. now right.
Qed.

Theorem height_bound U u v k : vlevel_wf U u -> vlevel_wf U v ->
  Forall (fun x => Forall (fun i => i <= cap U u v) x)
    (transcript (learn U u k) v).
Proof. intros. apply safe;auto. apply incl_refl. Qed.

Section Installed.
Context {J:ranks} {K:width} {n:name} {v:VLevel} (ok:valid J K [(n,v)]).
Let E := world J K [(n,v)].
Let ask := learn (S (K n)) (J n).

Lemma implements k : run (ask k) v = k (profile J K [(n,v)]).
Proof.
  unfold ask,learn,profile. rewrite answers. cbn [flat_map fst snd]. now rewrite app_nil_r.
Qed.

Theorem total_decision : run (ask total) v = true <-> collapsed E.
Proof. rewrite implements. exact (collapse ok). Qed.

Theorem selector_decision W x : vlevel_wf W x ->
  (run (ask (fun qs => test qs x)) v = true <-> equal_selectors E W x).
Proof. intro w. rewrite implements. exact (SupportSpectrum.exact ok w). Qed.
End Installed.

Print Assumptions answers.
Print Assumptions cost.
Print Assumptions small.
Print Assumptions below.
Print Assumptions safe.
Print Assumptions height_bound.
Print Assumptions implements.
Print Assumptions total_decision.
Print Assumptions selector_decision.
