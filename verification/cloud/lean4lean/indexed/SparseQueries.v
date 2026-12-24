(** Exact deterministic query complexity for the disjoint changes.
    Queries may have arbitrary height and depend on all prior replies. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate.

Fixpoint words d : list word :=
  match d with
  | 0 => [[]]
  | S j => map (cons false) (words j) ++ map (cons true) (words j)
  end.

Lemma lengths d w : In w (words d) <-> length w = d.
Proof.
  revert w. induction d as [|d ih];intros [|b w].
  - cbn;tauto.
  - cbn. intuition discriminate.
  - cbn [words]. rewrite in_app_iff,!in_map_iff. split.
    + intros [[x [eq _]]|[x [eq _]]];discriminate.
    + discriminate.
  - cbn [words]. rewrite in_app_iff,!in_map_iff. split.
    + intros [[x [eq m]]|[x [eq m]]];injection eq as _ <-;cbn;now rewrite (proj1 (ih _) m).
    + cbn. intro eq. injection eq as eq. destruct b;[right|left]; (exists w;split;[reflexivity|now apply ih]).
Qed.

Lemma count d : length (words d) = 2^d.
Proof.
  induction d;[reflexivity|].
  cbn [words]. rewrite length_app,!length_map. change (length (words d)+length (words d)=2^S d). rewrite IHd. cbn [Nat.pow]. lia.
Qed.

Lemma prepend (b:bool) (ws:list word) :
  NoDup ws -> NoDup (map (cons b) ws).
Proof.
  induction 1 as [|x xs no nd ih];[constructor|].
  cbn [map]. constructor;[|exact ih]. intro m. apply in_map_iff in m.
  destruct m as [y [eq hit]]. injection eq as ->. contradiction.
Qed.

Lemma distinct d : NoDup (words d).
Proof.
  induction d;[repeat constructor;tauto|]. cbn [words]. apply NoDup_app.
  - now apply prepend.
  - now apply prepend.
  - intros x p q. apply in_map_iff in p,q. destruct p as [u [<- _]],q as [v [bad _]]. discriminate.
Qed.

Definition splits d n (t:machine n) :=
  forall w, length w = d -> run t (changed w) <> run t (baseline d).

Theorem lower d n (t:machine n) : splits d t -> 2^d <= n.
Proof.
  intro different. assert (each : incl (words d)
    (map (read_word d) (transcript t (baseline d)))).
  { intros w m. apply lengths in m.
    destruct (HiddenCount.separate (different w m)) as [xs [hit neq]].
    apply in_map_iff. exists xs. split;[subst d;now apply reveal|assumption]. }
  pose proof (NoDup_incl_length (distinct d) each) as le.
  now rewrite count,length_map,HiddenCount.size in le.
Qed.

Lemma shallow n (t:machine n) w :
  limited 1 t -> run t (changed w) = run t (baseline (length w)).
Proof.
  induction t as [b|n xs next ih];[reflexivity|]. intros [cap ok]. cbn [run].
  rewrite low;[apply ih,ok|]. destruct xs;[cbn;lia|now inversion cap].
Qed.

Theorem height d n h (t:machine n) : splits d t -> limited h t -> 2 <= h.
Proof.
  intros diff cap. destruct (le_lt_dec 2 h);[assumption|]. exfalso.
  pose proof (repeat_length false d) as len.
  apply (diff _ len). replace (baseline d) with (baseline (length (repeat false d))) by now rewrite len. apply shallow.
  clear diff. induction t as [b|n xs next ih];[exact I|].
  split;[|intro r;apply ih,cap]. eapply Forall_impl;[|exact (proj1 cap)]. cbn. intros;lia.
Qed.

Definition probe d w := encode d (bits w) 2.
Fixpoint scan d (ws:list word) (b:bool) : machine (length ws) :=
  match ws as xs return machine (length xs) with
  | [] => stop b
  | w::rest => query (probe d w) (fun r => scan d rest (b || (1 <? r)))
  end.

Lemma answers d ws v : forall b,
  run (scan d ws b) v = b || existsb (fun w => 1 <? val (probe d w) v) ws.
Proof.
  induction ws;intro b;[now destruct b|]. cbn [scan run existsb]. rewrite IHws,orb_assoc. reflexivity.
Qed.

Lemma cap d ws : forall b, limited 2 (scan d ws b).
Proof.
  induction ws as [|w ws ih];intro b;[exact I|]. split;[|intro r;apply ih].
  unfold probe,encode. constructor;[lia|].
  clear ih. generalize (bits w). induction d;intro p;[constructor|].
  cbn [values]. constructor;[destruct (p 0);cbn;lia|].
  constructor;[destruct (p 0);cbn;lia|apply IHd].
Qed.

Lemma negative d : run (scan d (words d) false) (baseline d) = false.
Proof.
  rewrite answers. cbn [orb]. apply not_true_is_false. rewrite existsb_exists.
  intros [w [_ hit]]. unfold probe in hit. rewrite absent in hit. discriminate.
Qed.

Lemma positive d w : length w = d -> run (scan d (words d) false) (changed w) = true.
Proof.
  intro len. rewrite answers. cbn [orb]. apply existsb_exists.
  exists w. split;[now apply lengths|]. subst d. apply Nat.ltb_lt,detect.
Qed.

Definition family d v := v = baseline d \/ exists w, length w = d /\ v = changed w.
Definition decides d (P:VEnv -> Prop) n (t:machine n) :=
  forall v, family d v -> (run t v = true <-> P (world_at d v)).
Definition rank_two E := at_number E 2.

Lemma separates d P n (t:machine n) :
  (P = rank_two \/ P = collapsed) -> decides d P t -> splits d t.
Proof.
  intros test solve w eq. subst d.
  pose proof (solve _ (or_introl eq_refl)) as no.
  pose proof (solve _ (or_intror (ex_intro _ w (conj eq_refl eq_refl)))) as yes.
  destruct (below (length w)) as [x y], (above w) as [a b].
  intro same. rewrite same in yes.
  destruct test as [-> | ->];unfold rank_two in *;tauto.
Qed.

Lemma scan_correct d P : (P = rank_two \/ P = collapsed) ->
  decides d P (scan d (words d) false).
Proof.
  intros test v [->|[w [<- ->]]].
  - rewrite negative. destruct (below d) as [x y].
    destruct test as [-> | ->];unfold rank_two;intuition discriminate.
  - rewrite (@positive _ w eq_refl). destruct (above w) as [x y].
    destruct test as [-> | ->];unfold rank_two;tauto.
Qed.

Theorem exact_cost d P n h : (P = rank_two \/ P = collapsed) ->
  ((exists t:machine n, limited h t /\ decides d P t) <-> 2^d <= n /\ 2 <= h).
Proof.
  intro test. split.
  - intros [t [safe ok]]. pose proof (separates test ok) as split.
    exact (conj (lower split) (height split safe)).
  - intros [le hi]. rewrite <-count in le. induction le as [|n le ih].
    + exists (scan d (words d) false). split;[|exact (@scan_correct d P test)].
      pose proof (cap d (words d) false) as bound.
      generalize dependent (scan d (words d) false).
      intros t. induction t as [b|k xs next ih];[exact (fun x => I)|].
      intros [c a]. split;[|intro r;apply ih,a]. eapply Forall_impl;[|exact c]. cbn. intros;lia.
    + destruct ih as [t [safe ok]]. exists (query [] (fun _ => t)). split;[|exact ok].
      split;[constructor|auto].
Qed.

Theorem unrestricted d P n (t:machine n) : (P = rank_two \/ P = collapsed) ->
  (forall v, vlevel_wf (arity d) v -> depth v = 1 ->
    (run t v = true <-> P (world_at d v))) -> 2^d <= n.
Proof.
  intros test solve. apply (@lower d n t). apply (separates test).
  intros v [->|[w [<- ->]]].
  - destruct (base d) as [wf [dep _]]. exact (solve _ wf dep).
  - destruct (alternative w) as [wf dep]. exact (solve _ wf dep).
Qed.

Print Assumptions lengths.
Print Assumptions count.
Print Assumptions prepend.
Print Assumptions distinct.
Print Assumptions lower.
Print Assumptions shallow.
Print Assumptions height.
Print Assumptions answers.
Print Assumptions cap.
Print Assumptions negative.
Print Assumptions positive.
Print Assumptions separates.
Print Assumptions scan_correct.
Print Assumptions exact_cost.
Print Assumptions unrestricted.
