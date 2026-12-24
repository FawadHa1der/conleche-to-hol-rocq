(** Exact conversion cost for the closed arrow annotations of
    ArrowControl. All leaves denote the same closed bottom type.
    The public checker has a bounded alpha shortcut. On unequal
    products it descends into domains first. A mismatch with a
    sort has a different cost on the two sides. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy Universes SemanticModel
  DeclarativeTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows ArrowReader ArrowControl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition T a := etch bottom a.

Lemma closed a : forall n i, Syntax.lift n i (T a) = T a.
Proof.
  induction a as [k|a1 IHa1 a2 IHa2]; intros n i; [reflexivity|].
  change (Syntax.lift n i (EPi NameAnon BDefault (T a1) (Syntax.lift 1 0 (T a2))) =
    EPi NameAnon BDefault (T a1) (Syntax.lift 1 0 (T a2))).
  rewrite IHa2. cbn [Syntax.lift]. rewrite IHa1,IHa2. reflexivity.
Qed.

Lemma join a b : T (arr a b) = EPi NameAnon BDefault (T a) (T b).
Proof. change (T (arr a b)) with (EPi NameAnon BDefault (T a) (Syntax.lift 1 0 (T b))). rewrite closed. reflexivity. Qed.

Lemma fixed a : forall i x, subst i x (T a) = T a.
Proof.
  induction a; intros i x; [reflexivity|].
  rewrite join. cbn [subst]. now rewrite IHa1,IHa2.
Qed.

Lemma supported env a : core_supported env (T a) = true.
Proof. induction a; [reflexivity|]. rewrite join. cbn [core_supported]. now rewrite IHa1,IHa2. Qed.

Fixpoint rank (a:tree) :=
  match a with
  | leaf _ => LIMax (LSucc LZero) LZero
  | arr x y => LIMax (rank x) (rank y)
  end.

Fixpoint depth (a:tree) :=
  match a with
  | leaf _ => 1
  | arr _ y => S (depth y)
  end.

Lemma positive a : 1 <= depth a.
Proof. destruct a; cbn [depth]; lia. Qed.

Lemma clean a : level_has_meta (rank a) = false.
Proof. induction a; [reflexivity|]. cbn [rank level_has_meta]. now rewrite IHa1,IHa2. Qed.

Lemma scoped ps a : level_wf ps (rank a) = true.
Proof. induction a; [reflexivity|]. cbn [rank level_wf]. now rewrite IHa1,IHa2. Qed.

Definition timed {X} (cost fuel:nat) (ans:X) : result X :=
  if cost <=? fuel then Accept ans else Decline OutOfFuel.

(** IMax normalization on this grammar follows the right spine. The
    nonzero offset case can duplicate atoms, but never drops all. *)
Lemma normalize_zero a : forall u n,
  normalize_aux n (LIMax u (rank a)) [] 0 = timed (S (depth a)) n [].
Proof.
  induction a as [k|a1 IHa1 a2 IHa2]; intros u [|n]; try reflexivity.
  - destruct n; reflexivity.
  - change (normalize_aux (S n) (LIMax u (rank (arr a1 a2))) [] 0) with
      (combine_levels (normalize_aux n (LIMax u (rank a2)) [] 0)
        (normalize_aux n (LIMax (rank a1) (rank a2)) [] 0)).
    rewrite !IHa2. unfold timed. cbn [depth Nat.leb]. destruct n; [reflexivity|]. cbn. destruct (depth a2 <=? n); reflexivity.
Qed.

Lemma normalize_one a : forall u n,
  exists xs, xs <> [] /\
  normalize_aux n (LIMax u (rank a)) [] 1 = timed (S (depth a)) n xs.
Proof.
  induction a as [k|a1 IHa1 a2 IHa2]; intros u [|n]; try (exists [SubConst [] 1]; split; [discriminate|reflexivity]).
  - exists [SubConst [] 1;SubConst [] 1]. split; [discriminate|destruct n; reflexivity].
  - destruct (IHa2 u n) as [xs [nonempty l]], (IHa2 (rank a1) n) as [ys [_ r]].
    exists (xs ++ ys). split; [destruct xs; [contradiction|discriminate]|].
    change (normalize_aux (S n) (LIMax u (rank (arr a1 a2))) [] 1) with
      (combine_levels (normalize_aux n (LIMax u (rank a2)) [] 1)
        (normalize_aux n (LIMax (rank a1) (rank a2)) [] 1)).
    rewrite l,r. unfold timed. cbn [depth Nat.leb]. destruct n; [reflexivity|]. cbn. destruct (depth a2 <=? n); reflexivity.
Qed.

Theorem proof_level a n : level_equiv n (rank a) LZero = timed (depth a) n true.
Proof.
  unfold level_equiv, normalize_level. rewrite clean.
  destruct a; [destruct n; reflexivity|].
  cbn [rank].
  rewrite normalize_zero. destruct n; [reflexivity|].
  unfold timed. cbn [depth Nat.leb]. destruct (depth a2 <=? n); reflexivity.
Qed.

Theorem nonproof_level a n :
  level_equiv n (LSucc (rank a)) LZero = timed (S (depth a)) n false.
Proof.
  unfold level_equiv, normalize_level. cbn [level_has_meta]. rewrite clean.
  destruct n; [reflexivity|].
  destruct a; [destruct n; reflexivity|].
  destruct (normalize_one a2 (rank a1) n) as [xs [h e]].
  change (normalize_aux (S n) (LSucc (rank (arr a1 a2))) [] 0) with (normalize_aux n (LIMax (rank a1) (rank a2)) [] 1).
  rewrite e. destruct xs; [contradiction|].
  unfold timed. cbn [depth Nat.leb]. destruct n; [reflexivity|]. cbn. destruct (depth a2 <=? n); reflexivity.
Qed.

Section Machine.
Context (env:environment) (ps:list name).

Lemma sort_head g n u : check_level ps u = Accept tt ->
  whnf_method (checker (S n) env ps) g (ESort u) = Accept (ESort u).
Proof.
  intro h. change (run_whnf_rounds (S (Nat.pred normal_whnf_rounds))
    (whnf_round_step (checker n env ps) n env ps g) (ESort u) = Accept (ESort u)).
  generalize (Nat.pred normal_whnf_rounds). intro k.
  assert (step : whnf_round_step (checker n env ps) n env ps g (ESort u) =
    Accept (WhnfDone (ESort u))).
  { unfold whnf_round_step. cbn [whnf_core_step]. rewrite h. reflexivity. }
  cbn [run_whnf_rounds]. rewrite step. reflexivity.
Qed.

Lemma level_ok a : check_level ps (rank a) = Accept tt.
Proof. unfold check_level. now rewrite clean, scoped. Qed.

Lemma read_type a : forall n g c,
  infer_step (checker (S n) env ps) (S n) env ps c g (T a) =
  Accept (ESort (rank a)).
Proof.
  induction a as [i|a l b r]; intros n g c; [reflexivity|].
  rewrite join. cbn [infer_step].
  rewrite l, r. cbn [bind]. now rewrite !sort_head by apply level_ok.
Qed.

Lemma star a g n :
  infer_type_method (checker (S (S n)) env ps) g (T a) = Accept (ESort (rank a)).
Proof. apply read_type. Qed.

Lemma only rec : whnf_method (inference_only rec) = whnf_method rec.
Proof. reflexivity. Qed.
Lemma unchecked rec : infer_method (inference_only rec) = infer_type_method rec.
Proof. reflexivity. Qed.
Lemma only_core rec : whnf_core_method (inference_only rec) = whnf_core_method rec.
Proof. reflexivity. Qed.

Lemma star_sort g n a :
  sort_of (inference_only (checker (S (S n)) env ps)) g (ESort (rank a))
  = Accept (LSucc (rank a)).
Proof.
  unfold sort_of.
  change (infer_method _ _ _) with
    (bind (check_level ps (rank a)) (fun _ => Accept (ESort (LSucc (rank a))))).
  rewrite level_ok. cbn [bind inference_only].
  rewrite only.
  rewrite sort_head by exact (level_ok a). reflexivity.
Qed.

Definition cmp n g := defeq_method (checker n env ps) g.
Lemma mixed rec n g t s :
  core_quick (inference_only rec) n g t s = Accept None ->
  core_true_shortcut (inference_only rec) env g t s = Accept false ->
  whnf_core_method rec true g t = Accept t ->
  whnf_core_method rec true g s = Accept s ->
  core_lazy_delta (S n) (inference_only rec) n env ps g t s =
    Accept (ConversionStuck t s) ->
  defeq_step rec n env ps g t s =
   (irrelevant <- core_proof_irrel (inference_only rec) n g t s ;;
    match irrelevant with
    | Some ok => Accept ok
    | None => core_finish_conversion (inference_only rec) n env ps g t s
    end).
Proof.
  intros a b c d e. unfold defeq_step. rewrite a,b,only_core,c,d. cbn [bind].
  rewrite e. reflexivity.
Qed.

Lemma clash_right a n g :
  cmp n g (ESort LZero) (T a) = timed 4 n false.
Proof.
  destruct n as [|[|[|[|n]]]]; try (destruct a; reflexivity).
  change (defeq_step (checker (S (S (S n))) env ps) (S (S (S n))) env ps g
    (ESort LZero) (T a) = Accept false).
  rewrite mixed; try (destruct a; reflexivity).
  generalize (inference_only (checker (S (S (S n))) env ps)) (S (S (S n))).
  intros rec k. cbn [core_lazy_delta]. unfold core_offset.
  destruct (core_nat_ready env); destruct a; reflexivity.
Qed.

Lemma t_head a n g :
  whnf_core_method (checker (S n) env ps) true g (T a) = Accept (T a).
Proof. destruct a; reflexivity. Qed.

Lemma alpha_left a :
  core_alpha_eq (T a) (ESort LZero) = false.
Proof. destruct a; reflexivity. Qed.

Lemma quick_left rec g n a :
  core_quick rec n g (T a) (ESort LZero) = Accept None.
Proof. destruct a; reflexivity. Qed.

Lemma unit_left n g a :
  core_unit_like (inference_only (checker (S (S n)) env ps)) env g
    (T a) (ESort LZero) = Accept false.
Proof.
  unfold core_unit_like.
  rewrite only.
  rewrite unchecked.
  rewrite star. cbn [bind]. rewrite sort_head by apply level_ok. reflexivity.
Qed.

Lemma fallback_left n g a :
  let rec := inference_only (checker (S (S n)) env ps) in
  core_compare_fallback rec (S (S n)) env g (T a) (ESort LZero) = Accept false.
Proof. intros. destruct a; apply unit_left. Qed.

Lemma lazy_left rec g n a :
  core_lazy_delta (S n) rec n env ps g (T a) (ESort LZero) =
    Accept (ConversionStuck (T a) (ESort LZero)).
Proof.
  cbn [core_lazy_delta]. unfold core_offset.
  destruct (core_nat_ready env); destruct a; reflexivity.
Qed.

Lemma final_left rec g n a :
  core_finish_conversion rec n env ps g (T a) (ESort LZero) =
  compare_after_whnf rec n env g (T a) (ESort LZero).
Proof. destruct a; reflexivity. Qed.

Lemma after_left rec g n a :
  compare_after_whnf rec n env g (T a) (ESort LZero) =
  (ty <- infer_method rec g (T a) ;;
   sort <- sort_of rec g ty ;;
   prop <- level_equiv n sort LZero ;;
   if prop then sty <- infer_method rec g (ESort LZero) ;; defeq_method rec g ty sty
   else core_compare_fallback rec n env g (T a) (ESort LZero)).
Proof. destruct a; reflexivity. Qed.


Lemma read_short a c g :
  infer_step (checker 0 env ps) 0 env ps c g (T a) = Decline OutOfFuel.
Proof.
  induction a; [reflexivity|].
  rewrite join. cbn [infer_step]. now rewrite IHa1.
Qed.

Lemma clash_left a n g :
  cmp n g (T a) (ESort LZero) = timed (S (S (depth a))) n false.
Proof.
  destruct n as [|[|[|n]]].
  - reflexivity.
  - destruct a; reflexivity.
  - change (defeq_step (checker 1 env ps) 1 env ps g (T a) (ESort LZero) =
      timed (S (S (depth a))) 2 false).
    rewrite mixed; [|apply quick_left|reflexivity|apply t_head|reflexivity|apply lazy_left].
    unfold core_proof_irrel. rewrite unchecked.
    change (infer_type_method (checker 1 env ps) g (T a)) with
      (infer_step (checker 0 env ps) 0 env ps false g (T a)).
    rewrite read_short. destruct a; reflexivity.
  - change (defeq_step (checker (S (S n)) env ps) (S (S n)) env ps g (T a) (ESort LZero) =
      timed (S (S (depth a))) (S (S (S n))) false).
    rewrite mixed; [|apply quick_left|reflexivity|apply t_head|reflexivity|apply lazy_left].
    unfold core_proof_irrel. rewrite final_left, after_left, unchecked, star.
    cbn [bind]. rewrite star_sort. cbn [bind]. rewrite nonproof_level, fallback_left.
    unfold timed. cbn [Nat.leb]. destruct (depth a <=? S n); reflexivity.
Qed.

Definition pair_result (x y:result bool) :=
  (ok <- x ;; if ok then y else Accept false).

Lemma cmp_pi n g x y a b :
  cmp (S n) g (EPi NameAnon BDefault x y) (EPi NameAnon BDefault a b) =
  if core_alpha_eq (EPi NameAnon BDefault x y) (EPi NameAnon BDefault a b)
  then Accept true
  else pair_result (cmp n g x a) (cmp n (push_binding g x None) y b).
Proof.
  unfold cmp.
  change (defeq_method (checker (S n) env ps) g ?t ?s) with
    (defeq_step (checker n env ps) n env ps g t s).
  unfold defeq_step, core_quick.
  destruct (core_alpha_eq _ _); [reflexivity|].
  generalize (checker n env ps). intro rec.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  destruct (defeq_method rec g x a) as [[|]| |]; try reflexivity.
  destruct (defeq_method rec (push_binding g x None) y b); reflexivity.
Qed.

Definition short a b := core_alpha_eq (T a) (T b).
Lemma same_expr a b : expr_eqb (T a) (T b) = same_shape a b.
Proof.
  revert b; induction a as [i|x l y r]; intros [j|a b].
  - reflexivity.
  - destruct a; reflexivity.
  - destruct x; reflexivity.
  - rewrite !join. cbn [expr_eqb]. now rewrite l,r.
Qed.
Lemma short_sound a b : short a b = true -> same_shape a b = true.
Proof.
  unfold short, core_alpha_eq. destruct (core_alpha 256 (T a) (T b)) as [p rem] eqn:h.
  cbn. intros ->. rewrite <- same_expr. exact (core_alpha_sound _ _ _ _ h).
Qed.

Fixpoint cost (a b:tree) :=
  match a,b with
  | leaf _,leaf _ => 1
  | leaf _,arr _ _ => 5
  | arr x _,leaf _ => S (S (S (depth x)))
  | arr x y,arr z w =>
      if short a b then 1 else
      S (if same_shape x z then Nat.max (cost x z) (cost y w) else cost x z)
  end.

Lemma cost_pos a b : 1 <= cost a b.
Proof.
  destruct a,b; cbn [cost]; try lia.
  destruct (short _ _); lia.
Qed.

Lemma pair_timed l r p q n :
  pair_result (timed l n p) (timed r n q) =
  timed (if p then Nat.max l r else l) n (p && q).
Proof.
  unfold pair_result,timed. destruct p; cbn [andb];
    repeat match goal with |- context [?x <=? ?y] => destruct (Nat.leb_spec x y) end;
    try reflexivity; lia.
Qed.

Theorem conversion a : forall b n g, cmp n g (T a) (T b) = timed (cost a b) n (same_shape a b).
Proof.
  induction a as [i|x l y r]; intros [j|z w] [|n] g; try reflexivity.
  - change (T (leaf i)) with (EPi NameAnon BDefault (ESort LZero) (EBVar 0)).
    rewrite join,cmp_pi. cbn [cost]. rewrite clash_right. destruct z; destruct n as [|[|[|[|n]]]]; reflexivity.
  - change (T (leaf j)) with (EPi NameAnon BDefault (ESort LZero) (EBVar 0)).
    rewrite join,cmp_pi. cbn [cost]. rewrite clash_left.
    assert (h : core_alpha_eq (EPi NameAnon BDefault (T x) (T y))
        (EPi NameAnon BDefault (ESort LZero) (EBVar 0)) = false) by (destruct x; reflexivity).
    rewrite h. unfold timed. change (S (S (S (depth x))) <=? S n) with (S (S (depth x)) <=? n).
    destruct (S (S (depth x)) <=? n); reflexivity.
  - cbn [cost]. destruct (short _ _); reflexivity.
  - cbn [cost same_shape]. rewrite !join,cmp_pi.
    unfold short. rewrite !join.
    destruct (core_alpha_eq _ _) eqn:h.
    + rewrite <- !join in h. pose proof (short_sound h) as e. cbn [same_shape] in e. rewrite e. reflexivity.
    + rewrite l,r,pair_timed. reflexivity.
Qed.
End Machine.


(** Identical shapes bypass the recursive comparison precisely
    when their full expression has at most 256 nodes. *)
Fixpoint nodes (a:tree) :=
  match a with
  | leaf _ => 3
  | arr x y => S (nodes x + nodes y)
  end.

Lemma alpha_same a : forall b, same_shape a b = true ->
  forall n r, core_alpha n (T a) (T b) = (true,r) <-> n = nodes a + r.
Proof.
  induction a as [i|x l y s]; intros [j|z w] h n r; try discriminate.
  - destruct n as [|[|[|n]]]; cbn [nodes]; split; intro e; try discriminate;
      injection e as ->; reflexivity.
  - cbn [same_shape] in h. apply andb_true_iff in h as [a b].
    rewrite !join. cbn [nodes].
    destruct n; [split; discriminate|].
    cbn [core_alpha].
    split.
    + destruct (core_alpha n (T x) (T z)) as [[|] k] eqn:f; [|discriminate].
      intro g. apply (l z a) in f. apply (s w b) in g. lia.
    + intro h. assert (h1 : n = nodes x + (nodes y + r)) by lia.
      rewrite (proj2 (l z a _ _) h1). apply (s w b). reflexivity.
Qed.

Theorem fast_iff a b :
  short a b = true <-> same_shape a b = true /\ nodes a <= 256.
Proof.
  split.
  - intro h. pose proof (short_sound h) as e. split; [assumption|].
    unfold short, core_alpha_eq in h.
    destruct (core_alpha 256 (T a) (T b)) as [p r] eqn:q.
    cbn in h. subst p. apply (alpha_same e) in q. lia.
  - intros [e h]. unfold short,core_alpha_eq.
    rewrite (proj2 (alpha_same e 256 (256-nodes a)) ltac:(lia)). reflexivity.
Qed.

Corollary fast a b : short a b = same_shape a b && (nodes a <=? 256).
Proof.
  apply eq_true_iff_eq. rewrite fast_iff, andb_true_iff,Nat.leb_le. reflexivity.
Qed.

Print Assumptions T.
Print Assumptions closed.
Print Assumptions join.
Print Assumptions fixed.
Print Assumptions supported.
Print Assumptions rank.
Print Assumptions depth.
Print Assumptions positive.
Print Assumptions clean.
Print Assumptions scoped.
Print Assumptions timed.
Print Assumptions normalize_zero.
Print Assumptions normalize_one.
Print Assumptions proof_level.
Print Assumptions nonproof_level.
Print Assumptions sort_head.
Print Assumptions level_ok.
Print Assumptions read_type.
Print Assumptions star.
Print Assumptions only.
Print Assumptions unchecked.
Print Assumptions only_core.
Print Assumptions star_sort.
Print Assumptions cmp.
Print Assumptions mixed.
Print Assumptions clash_right.
Print Assumptions t_head.
Print Assumptions alpha_left.
Print Assumptions quick_left.
Print Assumptions unit_left.
Print Assumptions fallback_left.
Print Assumptions lazy_left.
Print Assumptions final_left.
Print Assumptions after_left.
Print Assumptions read_short.
Print Assumptions clash_left.
Print Assumptions pair_result.
Print Assumptions cmp_pi.
Print Assumptions short.
Print Assumptions same_expr.
Print Assumptions short_sound.
Print Assumptions cost.
Print Assumptions cost_pos.
Print Assumptions pair_timed.
Print Assumptions conversion.
Print Assumptions nodes.
Print Assumptions alpha_same.
Print Assumptions fast_iff.
Print Assumptions fast.
