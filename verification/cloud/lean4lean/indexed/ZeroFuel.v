(** A direct test against universe zero, with exactly the public
    normalizer's decline threshold. Avoid duplicating the right spine
    when nested imax nodes distribute over one another. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Universes Checker Declarations.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint zero u :=
  match u with
  | LZero => true
  | LMax a b => zero a && zero b
  | LIMax _ b => zero b
  | _ => false
  end.

(** right_cost b n gives the depth for imax a b if a costs n. *)
Fixpoint cost u :=
  match u with
  | LSucc a => S (cost a)
  | LMax a b => S (Nat.max (cost a) (cost b))
  | LIMax a b => right_cost b (cost a)
  | _ => 1
  end
with right_cost b n :=
  match b with
  | LZero | LMVar _ => 1
  | LParam _ => S n
  | LSucc v => S (Nat.max n (cost v))
  | LMax v w => S (Nat.max (right_cost v n) (right_cost w n))
  | LIMax v w => S (right_cost w (Nat.max n (cost v)))
  end.

Lemma monotone b x y : x <= y -> right_cost b x <= right_cost b y.
Proof.
  revert x y. induction b; intros x y le; cbn [right_cost]; try lia.
  - specialize (IHb1 x y le). specialize (IHb2 x y le). lia.
  - apply le_n_S,IHb2. lia.
Qed.

Lemma join b x y :
  right_cost b (Nat.max x y) = Nat.max (right_cost b x) (right_cost b y).
Proof.
  destruct (Nat.le_ge_cases x y).
  - rewrite !Nat.max_r; auto using monotone.
  - rewrite !Nat.max_l; auto using monotone.
Qed.

Lemma positive u : 0 < cost u.
Proof. destruct u; cbn [cost]; try lia. destruct u2; cbn [right_cost];lia. Qed.

Definition observe (r:result (list sublevel)) :=
  s <- r ;; Accept (match s with [] => true | _ => false end).
Definition both (r s:result bool) := x <- r ;; y <- s ;; Accept (x && y).
Definition budget f d (v:bool) : result bool :=
  if d <=? f then Accept v else Decline OutOfFuel.

Lemma combine r s :
  observe (combine_levels r s) = both (observe r) (observe s).
Proof. destruct r as [[]| |], s as [[]| |]; reflexivity. Qed.

Lemma together f d e x y :
  both (budget f d x) (budget f e y) = budget (S f) (S (Nat.max d e)) (x && y).
Proof.
  unfold budget. destruct (Nat.leb_spec d f), (Nat.leb_spec e f),
    (Nat.leb_spec (S (Nat.max d e)) (S f)); try lia; reflexivity.
Qed.

Lemma empty_atom path k :
  observe (Accept (const_atom path k)) = Accept (k =? 0).
Proof. destruct k; reflexivity. Qed.

Lemma variable r path k n :
  observe (xs <- r ;; Accept (const_atom path k ++ SubVar (guard_insert n path) n k :: xs)) =
  both (observe r) (Accept false).
Proof. destruct r as [[]| |], k;reflexivity. Qed.

Theorem normal f u path k : level_has_meta u = false ->
  observe (normalize_aux f u path k) = budget f (cost u) ((k =? 0) && zero u).
Proof.
  revert u path k. induction f as [|f ih]; intros u path k meta.
  { unfold budget. destruct (Nat.leb_spec (cost u) 0); [pose proof (positive u);lia|reflexivity]. }
  destruct u as [|a|a b|a b|n|n]; cbn [normalize_aux cost zero level_has_meta] in *;
    try discriminate.
  - rewrite empty_atom,andb_true_r. reflexivity.
  - rewrite ih by assumption. now rewrite andb_false_r.
  - apply orb_false_iff in meta as [p q].
    rewrite combine, !ih by assumption. rewrite together. now destruct (k =? 0).
  - apply orb_false_iff in meta as [p q].
    destruct b as [|b|b c|b c|n|n]; cbn [level_has_meta right_cost zero] in *;
      try discriminate.
    + rewrite empty_atom,andb_true_r. reflexivity.
    + rewrite combine, !ih by assumption. rewrite together. cbn [Nat.eqb].
      now rewrite !andb_false_l,!andb_false_r.
    + apply orb_false_iff in q as [q r].
      rewrite combine, !ih by (cbn [level_has_meta];now rewrite p).
      rewrite together. cbn [cost zero]. now destruct (k =? 0).
    + apply orb_false_iff in q as [q r].
      rewrite combine, !ih by (cbn [level_has_meta];rewrite r,orb_false_r;assumption).
      rewrite together. cbn [cost zero]. now rewrite join,andb_diag.
    + rewrite variable,ih by assumption. unfold budget.
      cbn [Nat.leb]. destruct (cost a <=? f); cbn [both bind]; now rewrite ?andb_false_r.
  - destruct k;reflexivity.
Qed.

Definition quick f u : result bool :=
  if level_has_meta u then Reject MetaVariable else budget f (cost u) (zero u).

Theorem exact f u : level_equiv f u LZero = quick f u.
Proof.
  unfold quick,level_equiv,normalize_level. destruct (level_has_meta u) eqn:m; [reflexivity|].
  pose proof (@normal f u [] 0 m) as h. cbn [Nat.eqb andb] in h. rewrite <- h.
  destruct f; [reflexivity|].
  destruct (normalize_aux (S f) u [] 0) as [[]| |];reflexivity.
Qed.

(** Actual repeated data under a successor. The full normalization
    of this linear input emits 2^n copies of the same constant. *)
Fixpoint tower n :=
  match n with 0 => LZero | S i => LIMax (LSucc LZero) (tower i) end.

Lemma guard_cost n x : right_cost (tower n) x = S n.
Proof. revert x. induction n;intro x;[reflexivity|]. cbn [tower right_cost]. now rewrite IHn. Qed.

Lemma guard_meta n : level_has_meta (tower n) = false.
Proof. induction n; [reflexivity|exact IHn]. Qed.

Lemma guard_zero n : zero (tower n) = true.
Proof. induction n; [reflexivity|exact IHn]. Qed.

Theorem empty_chain n a f :
  normalize_aux f (LIMax a (tower n)) [] 0 =
  if S n <=? f then Accept [] else Decline OutOfFuel.
Proof.
  revert a f. induction n as [|n ih];intros a [|f];try reflexivity.
  cbn [tower normalize_aux]. rewrite !ih. destruct f as [|f]; [reflexivity|]. cbn [Nat.leb].
  destruct (n <=? f); reflexivity.
Qed.

Theorem copies n a f : S n <= f ->
  normalize_aux f (LIMax a (tower n)) [] 1 =
    Accept (repeat (SubConst [] 1) (2^n)).
Proof.
  revert a f. induction n as [|n ih];intros a [|f] h;try lia;try reflexivity.
  cbn [tower normalize_aux]. rewrite !ih by lia.
  unfold combine_levels. cbn [bind]. rewrite <- repeat_app.
  f_equal. f_equal. rewrite Nat.pow_succ_r by lia. lia.
Qed.

Definition large n := LSucc (LIMax LZero (tower n)).

Theorem exponential n :
  normalize_level (n+2) (large n) = Accept (repeat (SubConst [] 1) (2^n)).
Proof.
  unfold large,normalize_level. cbn [level_has_meta]. rewrite guard_meta.
  replace (n+2) with (S (S n)) by lia. exact (@copies n LZero (S n) (le_n _)).
Qed.

Theorem answer n f : level_equiv f (large n) LZero =
  if n+2 <=? f then Accept false else Decline OutOfFuel.
Proof.
  rewrite exact. unfold quick,large,budget. cbn [level_has_meta cost zero].
  rewrite guard_meta,guard_cost. now replace (n+2) with (S (S n)) by lia.
Qed.

(** Replace just the zero comparison in the theorem admission path.
    This is an alternative procedure. LeanPort is unchanged. *)
Definition quick_prop f env ps ty :=
  inferred <- infer f env ps empty_context ty ;;
  reduced <- whnf f env ps empty_context inferred ;;
  match reduced with
  | ESort u =>
      z <- quick f u ;;
      if z then Accept tt else Reject MalformedDeclaration
  | _ => Reject ExpectedSort
  end.

Theorem same_prop f env ps ty :
  quick_prop f env ps ty = check_proposition f env ps ty.
Proof.
  unfold quick_prop,check_proposition.
  destruct (infer f env ps empty_context ty) as [e| |]; try reflexivity.
  cbn [bind]. destruct (whnf f env ps empty_context e) as [[]| |]; try reflexivity.
  cbn [bind]. now rewrite exact.
Qed.

Definition quick_admit f env decl :=
  match decl with
  | InputTheorem n ps ty body =>
      if name_mem n reserved_names then Reject MalformedDeclaration else
      _ <- check_header f env n ps ty ;;
      _ <- quick_prop f env ps ty ;;
      checked_constant f env n ps ty (Some body) DTheorem
  | _ => admit f env decl
  end.

Theorem same_admit f env decl : quick_admit f env decl = admit f env decl.
Proof. destruct decl; try reflexivity. unfold quick_admit. now rewrite same_prop. Qed.

Fixpoint quick_batch f env ds :=
  match ds with
  | [] => Accept env
  | d::rest => next <- quick_admit f env d ;; quick_batch f next rest
  end.

Theorem same_batch f env ds :
  quick_batch f env ds = check_declarations f env ds.
Proof.
  revert env. induction ds as [|d ds ih]; intro env; [reflexivity|].
  cbn [quick_batch check_declarations]. rewrite same_admit.
  destruct (admit f env d); [apply ih|reflexivity|reflexivity].
Qed.

Print Assumptions monotone.
Print Assumptions join.
Print Assumptions positive.
Print Assumptions combine.
Print Assumptions together.
Print Assumptions empty_atom.
Print Assumptions variable.
Print Assumptions normal.
Print Assumptions exact.
Print Assumptions guard_cost.
Print Assumptions guard_meta.
Print Assumptions guard_zero.
Print Assumptions empty_chain.
Print Assumptions copies.
Print Assumptions exponential.
Print Assumptions answer.
Print Assumptions same_prop.
Print Assumptions same_admit.
Print Assumptions same_batch.
