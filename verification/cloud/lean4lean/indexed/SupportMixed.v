(** Identify the input only. Once its charges are available, the
    output needs exactly the same questions as in the public-input
    procedure. The schedule has no output-depth parameter. *)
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
From Joint Require Import HiddenModel SupportCost SupportBoard SupportSample
  SupportSpectrum SupportLift SupportSurvey SupportJoint.

Fixpoint scan U ss : list data -> (list sample -> bool) -> machine (length ss * 2) :=
  match ss as ts return list data -> (list sample -> bool) -> machine (length ts * 2) with
  | [] => fun _ k => stop (k [])
  | s::rest => fun ts k =>
    let a := hd (0,[]) ts in
    query s (fun h => query (point U s a h)
      (fun y => scan U rest (List.tl ts) (fun qs => k (snapshot (fst a) h y::qs))))
  end.

Lemma scanned U ss u v k :
  run (scan U ss (table U ss u) k) v = k (map (fun s => read U s u v) ss).
Proof.
  revert k. induction ss as [|s rest ih];intro k;[reflexivity|].
  change (run (scan U rest (table U rest u)
    (fun qs => k (snapshot (val s u) (val s v)
        (val (point U s (report U s u) (val s v)) v)::qs))) v = k (map (fun s => read U s u v) (s::rest))).
  rewrite coordinates,ih. reflexivity.
Qed.

Definition mixed U k := survey U (grid U 1) (fun ts => scan U (grid U 1) ts k).

Theorem result U u v k : vlevel_wf U u ->
  run (follow (mixed U k) u) v = k (row U u v).
Proof.
  intro wf. unfold mixed. rewrite (surveyed wf (incl_refl _)). apply scanned.
Qed.

Theorem budget U :
  exists strategy : (list sample -> bool) ->
    plan (machine (2^U*2)) (2^U + U*2^(U-1)),
  forall k u v, vlevel_wf U u -> run (follow (strategy k) u) v = k (row U u v).
Proof.
  rewrite <-SupportSurvey.budget,<-count.
  exists (mixed U). intros. now apply result.
Qed.

Section Mixed.
Context {J:ranks} {K:width} {n:name} {v:VLevel} (ok:valid J K [(n,v)]).
Let E := world J K [(n,v)].
Let ask k := follow (mixed (S (K n)) k) (J n).

Lemma query_table k : run (ask k) v = k (profile J K [(n,v)]).
Proof.
  destruct (proj2 ok n v (or_introl eq_refl)) as [wu wv].
  unfold ask,profile. rewrite (result v k wu). cbn [flat_map fst snd]. now rewrite app_nil_r.
Qed.

Theorem total_mixed : run (ask total) v = true <-> collapsed E.
Proof. rewrite query_table. exact (collapse ok). Qed.

Theorem selector_mixed W x : vlevel_wf W x ->
  (run (ask (fun qs => test qs x)) v = true <-> equal_selectors E W x).
Proof. intro w. rewrite query_table. exact (SupportSpectrum.exact ok w). Qed.
End Mixed.

Print Assumptions scanned.
Print Assumptions result.
Print Assumptions budget.
Print Assumptions query_table.
Print Assumptions total_mixed.
Print Assumptions selector_mixed.
