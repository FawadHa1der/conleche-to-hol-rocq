(** Inverse weakening in the positive singleton. An arbitrary cut has
    a semantic retraction in the pointed graph model: extend a valuation
    by empty graphs at the missing positions. This works even for bottom,
    without supplying a syntactic proof of bottom. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StrengthReduction StrengthClosed StratChain
  WeakHead Interpret Injectivity SparseGraph SparseEval ConstantGraph.
From Joint Require HiddenGraph SparseSound.
From Reach Require Import Positive Pull Read Separate.
From Reach Require Header Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation sorts := HiddenGraph.sorts.
Local Abbreviation eval := (denote sorts meaning).
Local Abbreviation world := (Env sorts meaning).

Lemma extend_empty K G s : world G s ->
  exists t, world (K ++ G) t /\ forall i, eqv (t (length K + i)) (s i).
Proof.
  intro hs. induction K as [|A K ih].
  - exists s. split; [exact hs|intro; apply eqv_refl].
  - destruct ih as (t&ht&agree). exists (push t HiddenGraph.empty).
    split; [exact (conj ht (SparseSound.empty_el _))|exact agree].
Qed.

Lemma insert n k G H : VCtxLiftN n k G H ->
  forall s, world G s -> exists t, world H t /\
    forall i, eqv (t (vliftVar n i k)) (s i).
Proof.
  induction 1 as [K G l|k G H A cut ih]; intros s hs.
  - subst n. destruct (extend_empty K hs) as (t&ht&agree).
    exists t. split; [exact ht|]. intro i. unfold vliftVar. replace (i <? 0) with false by (symmetry; apply Nat.ltb_ge; lia). apply agree.
  - destruct hs as [env val]. destruct (ih _ env) as (t&ht&agree).
    exists (push t (s 0)). split.
    + split; [exact ht|].
      exact (El_congr (eqv_sym (denote_shift sorts meaning A agree)) (eqv_refl _) val).
    + intros [|i]; [apply eqv_refl|].
      exact (@shift_push t (SparseEval.tail s) (s 0) n k agree (S i)).
Qed.

Theorem cut_equal U n k G H x y : VCtxLiftN n k G H ->
  VIsDefEqU model U H (vliftN n k x) (vliftN n k y) ->
  forall s, world G s -> eqv (eval s x) (eval s y).
Proof.
  intros step [T h] s hs. destruct (insert step hs) as (t&ht&agree).
  pose proof (proj1 (ConstantGraph.sound HiddenGraph.hierarchy constants equations h ht)) as same.
  exact (eqv_trans (eqv_sym (denote_shift sorts meaning x agree))
    (eqv_trans same (denote_shift sorts meaning y agree))).
Qed.

Theorem cut_typed U n k G H x A : VCtxLiftN n k G H ->
  VHasType model U H (vliftN n k x) (vliftN n k A) ->
  forall s, world G s -> El (eval s A) (eval s x).
Proof.
  intros step h s hs. destruct (insert step hs) as (t&ht&agree).
  pose proof (proj2 (ConstantGraph.sound HiddenGraph.hierarchy constants equations h ht)) as sem.
  exact (El_congr (denote_shift sorts meaning A agree) (denote_shift sorts meaning x agree) sem).
Qed.

Theorem open_apart U n k H u : VCtxLiftN n k [B] H ->
  ~ VIsDefEqU model U H (vliftN n k Header.dom) (VSort u).
Proof.
  intros step h. pose proof (@cut_equal U n k [B] H Header.dom (VSort u) step h) as cut.
  pose proof (cut (push zero Header.point) (conj I Header.inside)) as pos.
  pose proof (cut (push zero HiddenGraph.empty) (conj I (SparseSound.empty_el _))) as neg.
  exact (Header.outside (proj2 (neg _) (proj1 (pos _) Header.observed))).
Qed.

Theorem products_apart U G : ~ VIsDefEqU model U G Focus.inferred target.
Proof.
  intro h. pose proof (ConstantGraph.closed_eq HiddenGraph.hierarchy constants equations h) as same.
  assert (test : eval zero Focus.inferred (ty (arr [] (ty atom)))).
  { split; [intros t m; contradiction|]. right. split; [apply Nat.lt_0_succ|constructor;constructor]. }
  destruct (proj1 (same _) test) as [_ bad].
  destruct bad as (ts & sub & more).
  assert (gone : ts = nil).
  { destruct ts as [|t ts]; [reflexivity|].
    destruct (sub t (or_introl eq_refl)) as [_ [w [no _]]]. contradiction. }
  subst ts. apply (proj1 (zero_case (ty (ty atom)))).
  exists []. split; [intros t m; contradiction|exact more].
Qed.

Theorem admission_apart U G : ~ VHasType model U G value target.
Proof.
  intro h.
  pose proof (proj2 (ConstantGraph.sound HiddenGraph.hierarchy constants equations h
    (ConstantGraph.env_empty sorts meaning G))) as typed.
  pose proof (app_el (@ConstantGraph.denote_cont sorts meaning zero (observe (VBVar 0)))
    typed (SparseSound.empty_el _)) as at_zero.
  assert (token : app (eval zero value) HiddenGraph.empty (ty atom)).
  { exists []. split; [intros t h'; contradiction|].
    split; [intros t h'; contradiction|exact marker]. }
  exact (proj1 (zero_case (ty (ty atom))) (proj1 at_zero _ token)).
Qed.

(** Syntactic cancellation for the original language. The removed
    context may contain any constants, including the recursor, as may
    all the intermediate terms and the common type of the endpoints. *)
Theorem original_cut U G x y : VCtxWF model U G ->
  constant_free x -> constant_free y -> vclosed x -> vclosed y ->
  VIsDefEqU model U G x y -> VIsDefEqU model U [] x y.
Proof.
  intros wg fx fy cx cy [T h]. apply (proj2 (conservative_untyped U (Forall_nil _) fx fy)).
  pose proof (translate h) as t. rewrite (interpret_free _ fx), (interpret_free _ fy) in t.
  set (J := map (interpret images) G) in *.
  assert (step : VCtxLiftN (length J) 0 [] J).
  { replace J with (J ++ []) at 2 by apply app_nil_r. constructor. reflexivity. }
  apply (proj1 (@empty_weakening U _ _ _ _ x y (contexts wg) step)).
  rewrite (@vclosedN_vliftN_eq x _ 0 cx), (@vclosedN_vliftN_eq y _ 0 cy).
  eexists. exact t.
Qed.

Theorem original_lambda U u x y :
  constant_free x -> constant_free y -> vlevel_wf U u -> vclosed x -> vclosed y ->
  VIsDefEqU model U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y) ->
  VIsDefEqU model U [] x y.
Proof.
  intros fx fy hu cx cy h. apply (proj2 (conservative_untyped U (Forall_nil _) fx fy)).
  apply (@empty_constant_bottom U u x y hu cx cy).
  exact (proj1 (@conservative_untyped U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y) (Forall_nil _) (conj (conj I I) fx) (conj (conj I I) fy)) h).
Qed.

(** Cofinal tests. A choice function at imax (q+2) u gives a choice
    function at u: choose a map Sort (q+1) -> X and apply it to Sort q.
    At valuations where u is zero, that arrow remains a proposition.
    This is the reason the guard cannot simply be replaced by max. *)
Definition shift_bottom q u :=
  VLam (VSort u) (VApp (VApp (VBVar 1)
    (VForallE (VSort (VLSucc q)) (VBVar 1))) (VSort q)).

Lemma shift_type E U q u v : vlevel_wf U u -> vlevel_wf U q -> vlevel_wf U v ->
  vlevel_equiv (VLIMax (VLSucc (VLSucc q)) u) v ->
  VHasType E U [bottom_at v] (shift_bottom q u) (bottom_at u).
Proof.
  intros hu hq hv same. set (J := [VSort u; bottom_at v]).
  set (D := VSort (VLSucc q)).
  assert (choice : VHasType E U J (VBVar 1) (bottom_at v)).
  { exact (VDF_bvar (VLookupSucc (VSort u) (VLookupZero (bottom_at v) []))). }
  assert (a : VHasType E U (D::J) (VBVar 1) (VSort u)).
  { exact (VDF_bvar (VLookupSucc D (VLookupZero (VSort u) [bottom_at v]))). }
  pose proof (VHasType_forallE (VHasType_sort E U J (VLSucc q) hq) a) as arrow.
  pose proof (VDF_defeqDF (@VDF_sortDF E U J (VLIMax (VLSucc (VLSucc q)) u) v (conj hq hu) hv same) arrow) as input.
  assert (f : VHasType E U J (VApp (VBVar 1) (VForallE D (VBVar 1)))
    (VForallE D (VBVar 1))) by exact (VHasType_app choice input).
  exact (VHasType_lam (VHasType_sort E U [bottom_at v] u hu)
    (VHasType_app f (VHasType_sort E U J q hq))).
Qed.

Lemma move_bottom E U q u v x y :
  VEnvClosed E -> vlevel_wf U u -> vlevel_wf U q -> vlevel_wf U v ->
  vlevel_equiv (VLIMax (VLSucc (VLSucc q)) u) v ->
  vclosed x -> vclosed y ->
  VIsDefEqU E U [bottom_at u] x y -> VIsDefEqU E U [bottom_at v] x y.
Proof.
  intros cl hu hq hv eq cx cy [T h].
  pose proof (@VIsDefEq_weakN E U _ _ _ _ cl h 1 1 [bottom_at u; bottom_at v]
    (@VCtxLiftN_succ 1 0 [] [bottom_at v] (bottom_at u)
      (VCtxLiftN_one (bottom_at v) []))) as lifted.
  rewrite (@vclosedN_vliftN_eq x _ 1 (vclosedN_mono x (Nat.le_0_l _) cx)),
    (@vclosedN_vliftN_eq y _ 1 (vclosedN_mono y (Nat.le_0_l _) cy)) in lifted.
  pose proof (VIsDefEqU_instN cl (VCtxInstN_zero [bottom_at v] _ _)
    (ex_intro _ _ lifted) (@shift_type E U q u v hu hq hv eq)) as result.
  now rewrite (@vclosedN_vinst_eq x _ 0 cx), (@vclosedN_vinst_eq y _ 0 cy) in result.
Qed.

(** At arity U there are at most 2^U + 1 zero patterns: either the
    rank is always positive, or it is positive precisely when at least
    one of a selected subset of the U coordinates is nonzero. *)
Fixpoint selected (p : nat -> bool) (U : nat) :=
  match U with
  | 0 => VLZero
  | S i => VLMax (if p i then VLParam i else VLZero) (selected p i)
  end.

Lemma selected_wf p U : vlevel_wf U (selected p U).
Proof.
  induction U as [|i ih]; [exact I|]. split.
  - destruct (p i); [apply Nat.lt_succ_diag_r|exact I].
  - exact (vlevel_wf_mono _ (Nat.le_succ_diag_r i) ih).
Qed.

Lemma selected_zero p U ls : vlevel_eval ls (selected p U) = 0 <->
  forall i, i < U -> p i = true -> nth i ls 0 = 0.
Proof.
  induction U as [|k ih]; [split; [intros; lia|reflexivity]|].
  cbn [selected vlevel_eval]. split.
  - intros h i lt hi. destruct (Nat.eq_dec i k) as [->|ne].
    + rewrite hi in h. cbn [vlevel_eval] in h. lia.
    + apply (proj1 ih); [lia|lia|exact hi].
  - intro hit. assert (z : vlevel_eval ls (selected p k) = 0).
    { apply (proj2 ih). intros i lt. apply hit. lia. }
    rewrite z, Nat.max_0_r. destruct (p k) eqn:b; [apply hit; [lia|exact b]|reflexivity].
Qed.

Definition guard (U : nat) (a : option (nat -> bool)) :=
  match a with Some p => selected p U | None => VLSucc VLZero end.

Lemma support U u : vlevel_wf U u -> exists a, forall ls,
  vlevel_eval ls u = 0 <-> vlevel_eval ls (guard U a) = 0.
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i]; intro ok.
  - exists (Some (fun _ => false)). intro ls. cbn [guard]. rewrite selected_zero.
    split; [intros ? ? ? h; discriminate|reflexivity].
  - exists None. intro ls. cbn. lia.
  - destruct (ih (proj1 ok)) as [a ha], (jh (proj2 ok)) as [b hb].
    destruct a as [p|], b as [q|].
    + exists (Some (fun i => orb (p i) (q i))). intro ls. cbn [vlevel_eval].
      assert (max0 : forall n m, Nat.max n m = 0 <-> n = 0 /\ m = 0) by (intros; lia).
      rewrite max0, ha, hb. cbn [guard]. rewrite !selected_zero.
      split.
      * intros [left right] i lt on. apply Bool.orb_true_iff in on as [on|on]; auto.
      * intro both. split; intros i lt on; apply both; [assumption| |assumption|];
          apply Bool.orb_true_iff; auto.
    + exists None. intro ls. specialize (hb ls). cbn [guard vlevel_eval] in *. lia.
    + exists None. intro ls. specialize (ha ls). cbn [guard vlevel_eval] in *. lia.
    + exists None. intro ls. specialize (ha ls). cbn [guard vlevel_eval] in *. lia.
  - destruct (jh (proj2 ok)) as [a ha]. exists a. intro ls. rewrite <- ha.
    cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (vlevel_eval ls v); lia.
  - exists (Some (Nat.eqb i)). intro ls. cbn [guard vlevel_eval]. rewrite selected_zero.
    split.
    + intros z j lt h. apply Nat.eqb_eq in h. now subst j.
    + intro all. exact (all i ok (Nat.eqb_refl i)).
Qed.

Fixpoint high U n :=
  match n with 0 => selected (fun _ => true) U | S m => VLSucc (high U m) end.

Lemma high_wf U n : vlevel_wf U (high U n).
Proof. induction n; [apply selected_wf|exact IHn]. Qed.

Lemma high_mono U n m : n <= m -> vlevel_le (high U n) (high U m).
Proof. intros le ls. induction le; [apply le_n|cbn [high vlevel_eval]; lia]. Qed.

Lemma selected_le U p : vlevel_le (selected p U) (high U 0).
Proof.
  intro ls. induction U as [|k ih]; [apply le_n|].
  cbn [selected high vlevel_eval] in *. destruct (p k); cbn [vlevel_eval]; lia.
Qed.

Lemma high_bound U u : vlevel_wf U u -> exists n, vlevel_le u (high U n).
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i]; intro ok.
  - exists 0. intro ls. apply Nat.le_0_l.
  - destruct (ih ok) as [n bound]. exists (S n). intro ls. apply le_n_S, bound.
  - destruct (ih (proj1 ok)) as [n hn], (jh (proj2 ok)) as [m hm].
    exists (Nat.max n m). intro ls. apply Nat.max_lub.
    + exact (Nat.le_trans _ _ _ (hn ls) (high_mono U (Nat.le_max_l n m) ls)).
    + exact (Nat.le_trans _ _ _ (hm ls) (high_mono U (Nat.le_max_r n m) ls)).
  - destruct (ih (proj1 ok)) as [n hn], (jh (proj2 ok)) as [m hm].
    exists (Nat.max n m). intro ls. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    pose proof (Nat.le_trans _ _ _ (hn ls) (high_mono U (Nat.le_max_l n m) ls)).
    pose proof (Nat.le_trans _ _ _ (hm ls) (high_mono U (Nat.le_max_r n m) ls)).
    destruct (vlevel_eval ls v); lia.
  - exists 0. intro ls. induction U as [|k ih]; [inversion ok|].
    cbn [selected high vlevel_eval vlevel_wf] in *. destruct (Nat.eq_dec i k) as [->|ne].
    + apply Nat.le_max_l.
    + apply Nat.le_trans with (m:=vlevel_eval ls (selected (fun _ => true) k)); [apply ih; lia|apply Nat.le_max_r].
Qed.

Definition rank U n a := VLIMax (VLSucc (VLSucc (high U n))) (guard U a).

Lemma rank_wf U n a : vlevel_wf U (rank U n a).
Proof. split; [apply high_wf|destruct a; [apply selected_wf|exact I]]. Qed.

Lemma cofinal U u : vlevel_wf U u -> exists n a, forall m, n <= m ->
  vlevel_equiv (VLIMax (VLSucc (VLSucc (high U m))) u) (rank U m a).
Proof.
  intro ok. destruct (support ok) as [a zeroes], (high_bound ok) as [n bound].
  exists n, a. intros m le ls.
  pose proof (Nat.le_trans _ _ _ (bound ls) (high_mono U le ls)) as small.
  assert (short : vlevel_eval ls (guard U a) <= S (vlevel_eval ls (high U m))).
  { destruct a as [p|]; [|cbn; lia].
    pose proof (Nat.le_trans _ _ _ (selected_le U p ls) (high_mono U (Nat.le_0_l m) ls)).
    cbn [guard]. lia. }
  specialize (zeroes ls). cbn [rank vlevel_eval]. unfold vlevel_imax_nat.
  destruct (vlevel_eval ls u), (vlevel_eval ls (guard U a)); lia.
Qed.

(** Only endpoints involving a constant remain. They must pass both
    an empty-theory equality test and a sparse graph equality test.
    It suffices to check an unbounded subsequence for each zero pattern. *)
Definition residual := forall U a x y,
  vclosed x -> vclosed y -> ~ (constant_free x /\ constant_free y) ->
  VIsDefEqU venv_empty U [] (interpret images x) (interpret images y) ->
  (forall s, eqv (eval s x) (eval s y)) ->
  forall n, exists m, n <= m /\
    (VIsDefEqU model U [bottom_at (rank U m a)] x y ->
     VIsDefEqU model U [] x y).

Lemma has_constant x : constant_free x \/ ~ constant_free x.
Proof. induction x; cbn; tauto. Qed.

Lemma graph_test U x y G : vclosed x -> vclosed y ->
  VIsDefEqU model U G x y -> forall s, eqv (eval s x) (eval s y).
Proof.
  intros cx cy h.
  assert (step : VCtxLiftN (length G) 0 [] G).
  { replace G with (G ++ []) at 2 by apply app_nil_r. constructor. reflexivity. }
  assert (lift : VIsDefEqU model U G (vliftN (length G) 0 x) (vliftN (length G) 0 y)).
  { now rewrite (@vclosedN_vliftN_eq x _ 0 cx), (@vclosedN_vliftN_eq y _ 0 cy). }
  intro s. exact (cut_equal step lift (s:=s) I).
Qed.

Lemma empty_test U u x y : vlevel_wf U u -> vclosed x -> vclosed y ->
  VIsDefEqU model U [bottom_at u] x y ->
  VIsDefEqU venv_empty U [] (interpret images x) (interpret images y).
Proof.
  intros hu cx cy [T h].
  assert (wg : VCtxWF venv_empty U [bottom_at u])
    by exact (conj I (bottom_type venv_empty U u [] hu)).
  apply (proj1 (@empty_weakening U 1 0 [] _ (interpret images x) (interpret images y) wg
    (VCtxLiftN_one (bottom_at u) []))).
  rewrite !interpret_liftN by exact closed.
  rewrite (@vclosedN_vliftN_eq x _ 0 cx), (@vclosedN_vliftN_eq y _ 0 cy).
  exists (interpret images T). exact (translate h).
Qed.

Theorem residual_iff : residual <-> closed_bottom_conservative model.
Proof.
  split.
  - intros test U u x y hu cx cy h.
    assert (cases : (constant_free x /\ constant_free y) \/ ~ (constant_free x /\ constant_free y))
      by (pose proof (has_constant x); pose proof (has_constant y); tauto).
    destruct cases as [[fx fy]|notpure].
    + exact (@original_cut U [bottom_at u] x y (conj I (bottom_type model U u [] hu)) fx fy cx cy h).
    + destruct (cofinal hu) as (n&a&cover).
      destruct (test U a x y cx cy notpure (empty_test hu cx cy h)
        (graph_test cx cy h) n) as (m&le&cancel).
      exact (cancel (move_bottom (VEnvWF_closed (VEnvDeclsWF_to_VEnvWF Positive.history))
        hu (high_wf U m) (rank_wf U m a) (cover m le) cx cy h)).
  - intros all U a x y cx cy _ _ _ n. exists n. split; [apply le_n|].
    exact (all U _ x y (rank_wf U n a) cx cy).
Qed.

Theorem remaining : DefEqInjectivity model <-> SortedPiCancellation model /\ residual.
Proof.
  rewrite Pull.remaining, residual_iff. split.
  - intros [pi bot]. exact (conj pi (constant_to_closed bot)).
  - intros [pi bot]. pose proof (VEnvDeclsWF_to_VEnvWF Positive.history) as wf.
    exact (conj pi (closed_to_constant wf (pi_implies_cast_fibers wf pi) bot)).
Qed.

Print Assumptions extend_empty.
Print Assumptions insert.
Print Assumptions cut_equal.
Print Assumptions cut_typed.
Print Assumptions open_apart.
Print Assumptions products_apart.
Print Assumptions admission_apart.
Print Assumptions original_cut.
Print Assumptions original_lambda.
Print Assumptions shift_type.
Print Assumptions move_bottom.
Print Assumptions selected_wf.
Print Assumptions selected_zero.
Print Assumptions support.
Print Assumptions high_wf.
Print Assumptions high_mono.
Print Assumptions selected_le.
Print Assumptions high_bound.
Print Assumptions rank_wf.
Print Assumptions cofinal.
Print Assumptions has_constant.
Print Assumptions graph_test.
Print Assumptions empty_test.
Print Assumptions residual_iff.
Print Assumptions remaining.
