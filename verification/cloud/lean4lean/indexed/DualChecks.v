(** Compare the two independent inputs to the open call: the
    constructor and the selector index. Test the executable using
    both canonical and conditional universe expressions. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations Inductive SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive test := generic | prop | type | guarded | hidden.
Definition level_of p :=
  match p with
  | generic => u
  | prop => LZero
  | type => LSucc LZero
  | guarded => LIMax (LSucc u) u
  | hidden => LIMax (LSucc u) LZero
  end.
Definition rank p :=
  match p with
  | generic => a
  | prop => VLZero
  | type => VLSucc VLZero
  | guarded => VLIMax (VLSucc a) a
  | hidden => VLIMax (VLSucc a) VLZero
  end.
Definition zero p :=
  match p with prop | hidden => true | _ => false end.
Definition at_level p := subst_levels [alpha] [level_of p].
Definition loc p :=
  push_binding (push_binding (push_binding empty_context
    (at_level p (motive LZero)) None) (at_level p atL) None) (at_level p atR) None.
Definition term p b i := at_level p (lhs b i).
Definition out p b i := at_level p (EApp (EApp (EBVar 2) (index i)) (ctor b)).
Definition accepts p b i := Bool.eqb b i || zero p.
Definition cross_fuel p :=
  match p with type => 8 | guarded => 9 | _ => 7 end.
Definition threshold p b i :=
  if Bool.eqb b i then 3 else cross_fuel p.
Definition check_result p b i n : result unit :=
  if Nat.leb (threshold p b i) n then
    if accepts p b i then Accept tt else Reject TypeMismatch
  else Decline OutOfFuel.
Definition infer_result p b i n : result expr :=
  if Nat.leb (if Bool.eqb b i then 2 else cross_fuel p) n then
    if accepts p b i then Accept (out p b i) else Reject TypeMismatch
  else Decline OutOfFuel.

Lemma reads p b i :
  context [alpha] (bound_context (loc p)) = Some (map (vinstL [rank p]) G) /\
  read [alpha] (length G) (term p b i) = Some (vinstL [rank p] (X b i)) /\
  read [alpha] (length G) (reduct b) = Some (Y b) /\
  read [alpha] (length G) (out p b i) = Some (vinstL [rank p] (Z b i)).
Proof. destruct p,b,i; repeat split; reflexivity. Qed.

Theorem exact_reduction p b i n :
  whnf n block [alpha] (loc p) (term p b i) =
    if Nat.leb 3 n then Accept (reduct b) else Decline OutOfFuel.
Proof. destruct n as [|[|[|n]]],p,b,i; reflexivity. Qed.

Lemma exact_good p b n :
  infer n block [alpha] (loc p) (term p b b) = infer_result p b b n /\
  check_defeq n block [alpha] (loc p) (term p b b) (reduct b) = check_result p b b n.
Proof. destruct n as [|[|[|n]]],p,b; split; reflexivity. Qed.

Lemma exact_cross p b n :
  infer n block [alpha] (loc p) (term p b (negb b)) = infer_result p b (negb b) n /\
  check_defeq n block [alpha] (loc p) (term p b (negb b)) (reduct b) =
    check_result p b (negb b) n.
Proof. destruct n as [|[|[|[|[|[|[|[|[|n]]]]]]]]],p,b; split; reflexivity. Qed.

Theorem exact_run p b i n :
  infer n block [alpha] (loc p) (term p b i) = infer_result p b i n /\
  check_defeq n block [alpha] (loc p) (term p b i) (reduct b) = check_result p b i n.
Proof.
  destruct b,i; [exact (exact_good p true n)|exact (exact_cross p true n)
    |exact (exact_cross p false n)|exact (exact_good p false n)].
Qed.

(** The type returned by inference keeps the written index. Convert
    the result family as well as the call itself. *)
Lemma branch_output {W v} (w:vlevel_wf W v) b i :
  (b = i \/ vlevel_equiv v VLZero) ->
  VIsDefEq E W (map (vinstL [v]) G) (vinstL [v] (X b i))
    (Y b) (vinstL [v] (Z b i)).
Proof.
  intro p. pose proof (@branch_eq W v w b i p) as e.
  destruct p as [<-|z]; [exact e|].
  pose proof (Forall_cons v w (Forall_nil _)) as sub.
  pose proof (VIsDefEq_weak0 (map (vinstL [v]) G) (VEnvWF_closed wf)
    (proj2 (projections_exact wf small_injective w) z)) as pq.
  assert (m : VHasType E 1 G (VBVar 2) (LimitTelescope.motive VLZero)).
  { apply VDF_bvar. exact (VLookupSucc LimitTelescope.atR (VLookupSucc LimitTelescope.atL
      (VLookupZero (LimitTelescope.motive VLZero) []))). }
  pose proof (VIsDefEq_instL sub m) as mot.
  destruct b,i; try exact e.
  - exact (VDF_defeqDF (VDF_appDF (VDF_appDF mot pq)
      (VIsDefEq_instL sub (tl (base VLZero) G))) e).
  - exact (VDF_defeqDF (VDF_appDF (VDF_appDF mot (VDF_symm pq))
      (VIsDefEq_instL sub (tr (base VLZero) G))) e).
Qed.

Lemma rank_ok p : vlevel_wf 1 (rank p).
Proof. destruct p; cbn; auto. Qed.

Lemma zero_iff p : zero p = true <-> vlevel_equiv (rank p) VLZero.
Proof.
  destruct p; split; try discriminate; try (intros _ ls; reflexivity);
    try reflexivity; intro h; specialize (h [1]); discriminate.
Qed.

Lemma allowed p b i :
  accepts p b i = true <-> b = i \/ vlevel_equiv (rank p) VLZero.
Proof. unfold accepts. rewrite orb_true_iff, Bool.eqb_true_iff, zero_iff. reflexivity. Qed.

Theorem check_iff p b i n :
  check_defeq n block [alpha] (loc p) (term p b i) (reduct b) = Accept tt <->
  threshold p b i <= n /\ VExprWF E 1 (map (vinstL [rank p]) G) (vinstL [rank p] (X b i)).
Proof.
  rewrite (proj2 (exact_run p b i n)), (@type_exact 1 _ (rank_ok p) b i),
    <- (allowed p b i), <- Nat.leb_le. unfold check_result.
  destruct (Nat.leb _ _), (accepts p b i); intuition discriminate.
Qed.

Definition agreement ds p b i n :=
  exists D x y T,
    context [alpha] (bound_context (loc p)) = Some D /\
    read [alpha] (length D) (term p b i) = Some x /\
    read [alpha] (length D) (reduct b) = Some y /\
    read [alpha] (length D) (out p b i) = Some T /\
    VCtxWF E 1 D /\
    whnf n ds [alpha] (loc p) (term p b i) = Accept (reduct b) /\
    infer n ds [alpha] (loc p) (term p b i) = Accept (out p b i) /\
    VIsDefEq E 1 D x y T.

Theorem admitted_exact k recs ds p b i n :
  attempt k recs = Accept ds ->
  (check_defeq n ds [alpha] (loc p) (term p b i) (reduct b) = Accept tt <->
   agreement ds p b i n).
Proof.
  intro h. rewrite (proj2 (recursors_forced h)), check_iff.
  destruct (reads p b i) as [g [l [r t]]].
  pose proof (rank_ok p) as w.
  assert (d : length (map (vinstL [rank p]) G) = length G) by apply length_map.
  split.
  - intros [bound ty].
    pose proof (proj1 (@type_exact 1 _ w b i) ty) as ok.
    do 4 eexists. split; [exact g|]. rewrite d.
    split; [exact l|]. split; [exact r|]. split; [exact t|].
    split; [exact (context_wf w)|].
    assert (enough : 3 <= n) by (destruct p,b,i; cbn in bound; lia).
    rewrite exact_reduction, (proj2 (Nat.leb_le _ _) enough).
    split; [reflexivity|].
    split; [|exact (@branch_output 1 _ w b i ok)].
    rewrite (proj1 (exact_run p b i n)). unfold infer_result.
    rewrite (proj2 (allowed p b i) ok).
    assert (fuel : (if Bool.eqb b i then 2 else cross_fuel p) <= n)
      by (unfold threshold in bound; destruct (Bool.eqb b i); lia).
    now rewrite (proj2 (Nat.leb_le _ _) fuel).
  - intros [D [x [y [T [dg [dx [_ [_ [_ [wh [inf e]]]]]]]]]]].
    rewrite exact_reduction in wh.
    rewrite (proj1 (exact_run p b i n)) in inf. unfold infer_result in inf.
    assert (bound : threshold p b i <= n).
    { unfold threshold. destruct (Bool.eqb b i).
      - apply Nat.leb_le. destruct (3 <=? n); congruence.
      - apply Nat.leb_le. destruct (cross_fuel p <=? n); congruence. }
    rewrite g in dg. injection dg as <-. change (read [alpha] (length G) (term p b i) = Some x) in dx.
    rewrite l in dx. injection dx as <-.
    exact (conj bound (ex_intro _ _ (VIsDefEq_refl_l e))).
Qed.

Print Assumptions reads.
Print Assumptions exact_reduction.
Print Assumptions exact_good.
Print Assumptions exact_cross.
Print Assumptions exact_run.
Print Assumptions branch_output.
Print Assumptions rank_ok.
Print Assumptions zero_iff.
Print Assumptions allowed.
Print Assumptions check_iff.
Print Assumptions admitted_exact.
