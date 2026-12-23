(** A path of conversions need not be a single equality at some
    common type. For sorts the two thresholds are one level apart. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratClosed StrengthClosed
  Spectrum Overlap Fragment.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition shallow n u := forall ls, S (S (vlevel_eval ls u)) <= n.
Definition link n u v := vlevel_equiv u v \/ (shallow n u /\ shallow n v).
Definition detects (E:VEnv) n :=
  forall W G u v, VCtxWF E W G -> cast_path E W G (VSort u) (VSort v) ->
    link n u v.

Lemma sort_path E W G u T :
  VEnvWF E -> VCtxWF E W G -> VHasType E W G (VSort u) T ->
  cast_path E W G (VSort (VLSucc u)) T.
Proof.
  intros wf wg ty. destruct (peel_cast wf wg
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg ty)))) as [S [core path]].
  inversion core; subst.
  eapply cast_join; [apply cast_edge with (u:=VLSucc (VLSucc u))|exact path].
  apply VDF_sortDF; try assumption. intro ls; simpl; f_equal; auto.
Qed.

Lemma link_refl n u : link n u u.
Proof. left. intro; reflexivity. Qed.

Section Cutoff.
Context {E:VEnv} {n:nat} (wf:VEnvWF E) (sel:at_number E n).
Context {W:nat} {G:list VExpr} (wg:VCtxWF E W G).

Lemma low_path u : 3 <= n -> vlevel_wf W u -> shallow n u ->
  cast_path E W G (VSort u) strat_bottom.
Proof.
  intros three wu lo. pose proof (ceiling_spec u) as p.
  destruct (ceiling u) as [k|].
  2: { destruct (p n) as [ls h]. specialize (lo ls). lia. }
  specialize (lo []). rewrite p in lo.
  pose proof (@vlevel_wf_mono 0 W _ (Nat.le_0_l W) (strat_numeral_wf (S k))) as wk.
  eapply (@below_bottom E W G n (S k) _ wf sel three ltac:(lia) wg).
  eapply VDF_defeqDF; [|exact (VHasType_sort E W G u wu)].
  apply VDF_sortDF; [assumption|assumption|].
  intro ls. rewrite strat_numeral_eval. simpl; now rewrite p.
Qed.

Lemma link_path u v : vlevel_wf W u -> vlevel_wf W v ->
  link n u v -> cast_path E W G (VSort u) (VSort v).
Proof.
  intros wu wv l.
  assert (alt : vlevel_equiv u v \/ (3 <= n /\ shallow n u /\ shallow n v)).
  { destruct l as [e|[a b]]; [now left|].
    destruct (le_lt_dec 3 n) as [h|h]; [now right|].
    left. intro ls. specialize (a ls); specialize (b ls); lia. }
  destruct alt as [eq|[three [a b]]].
  - exact (cast_edge (@VDF_sortDF E W G u v wu wv eq)).
  - exact (cast_join (low_path three wu a) (cast_reverse (low_path three wv b))).
Qed.

Lemma link_eq u v : vlevel_wf W u -> vlevel_wf W v ->
  link n (VLSucc u) (VLSucc v) -> VIsDefEq E W G (VSort u) (VSort v) (VSort (VLSucc u)).
Proof.
  intros wu wv [eq|[a b]].
  - apply VDF_sortDF; try assumption. intro ls. exact (Nat.succ_inj _ _ (eq ls)).
  - assert (three : 3 <= n) by (specialize (a []); cbn in a; lia).
    pose proof (prop_self wf (@downward E n 3 wf three sel) wg) as self.
    pose proof (@sort_prop E n wf sel three W G u wg a wu) as x.
    pose proof (@sort_prop E n wf sel three W G v wg b wv) as y.
    eapply cast_apply; [|exact (VDF_proofIrrel self x y)].
    apply cast_reverse. apply link_path; [assumption|exact I|].
    right. split; [exact a|intro ls; cbn; lia].
Qed.

Context (separate:detects E n).

Theorem cast_exact u v : vlevel_wf W u -> vlevel_wf W v ->
  (cast_path E W G (VSort u) (VSort v) <-> link n u v).
Proof.
  intros wu wv. split; [apply (separate wg)|now apply link_path].
Qed.

Theorem sort_typing u v : vlevel_wf W u -> vlevel_wf W v ->
  (VHasType E W G (VSort u) (VSort v) <-> link n (VLSucc u) v).
Proof.
  intros wu wv. split.
  - intro t. exact (separate wg (sort_path wf wg t)).
  - intro h. exact (cast_apply (link_path (u:=VLSucc u) wu wv h) (VHasType_sort E W G u wu)).
Qed.

Theorem shared_sort_type u v T :
  VHasType E W G (VSort u) T -> VHasType E W G (VSort v) T ->
  VIsDefEq E W G (VSort u) (VSort v) T.
Proof.
  intros x y. pose proof (sort_path wf wg x) as p.
  pose proof (cast_join p (cast_reverse (sort_path wf wg y))) as r.
  exact (cast_apply p (link_eq (VIsDefEq_sort_inv_l x) (VIsDefEq_sort_inv_l y)
    (separate wg r))).
Qed.

Theorem sort_equality u v : vlevel_wf W u -> vlevel_wf W v ->
  (VIsDefEqU E W G (VSort u) (VSort v) <-> link n (VLSucc u) (VLSucc v)).
Proof.
  intros wu wv. split.
  - intros [T e]. apply (separate wg).
    exact (cast_join (sort_path wf wg (VIsDefEq_refl_l e))
      (cast_reverse (sort_path wf wg (VIsDefEq_refl_r e)))).
  - intros l. eexists. exact (link_eq wu wv l).
Qed.
End Cutoff.

Lemma injective_below_four E n :
  VEnvWF E -> detects E n -> n <= 3 -> SortedSortInjectivity E.
Proof.
  intros wf see le W G u v wg [l e].
  destruct (see _ _ _ _ wg (cast_join (sort_path wf wg (VIsDefEq_refl_l e))
    (cast_reverse (sort_path wf wg (VIsDefEq_refl_r e))))) as [eq|[a b]].
  - intro ls. exact (Nat.succ_inj _ _ (eq ls)).
  - intro ls. specialize (a ls). specialize (b ls). cbn in a,b. lia.
Qed.

Lemma fourth_not_injective E : VEnvWF E -> at_number E 4 -> ~ SortedSortInjectivity E.
Proof.
  intros wf s inj.
  assert (l:link 4 (VLSucc VLZero) (VLSucc (VLSucc VLZero))).
  { right. split; intro ls; simpl; lia. }
  pose proof (@link_eq E 4 wf s 0 [] I VLZero (VLSucc VLZero) I I l) as e.
  discriminate (inj 0 [] _ _ I (ex_intro _ _ e) []).
Qed.

(** At three, two low sorts are joined through a sequence of
    well-typed edges even though they have no common type. *)
Theorem third_gap E : VEnvWF E -> at_number E 3 -> detects E 3 ->
  cast_path E 0 [] (VSort VLZero) (VSort (VLSucc VLZero)) /\
  ~ exists T, VHasType E 0 [] (VSort VLZero) T /\
              VHasType E 0 [] (VSort (VLSucc VLZero)) T.
Proof.
  intros wf s see. split.
  - apply (@link_path E 3 wf s 0 [] I VLZero (VLSucc VLZero) I I). right. split; intros ls; cbn; lia.
  - intros [T [a b]]. destruct (@see 0 [] _ _ I (cast_join (@sort_path E 0 [] _ _ wf I a)
      (cast_reverse (@sort_path E 0 [] _ _ wf I b)))) as [e|[_ lo]].
    + discriminate (e []).
    + specialize (lo []). cbn in lo. lia.
Qed.

Print Assumptions sort_path.
Print Assumptions low_path.
Print Assumptions link_path.
Print Assumptions link_eq.
Print Assumptions cast_exact.
Print Assumptions sort_typing.
Print Assumptions shared_sort_type.
Print Assumptions sort_equality.
Print Assumptions injective_below_four.
Print Assumptions fourth_not_injective.
Print Assumptions third_gap.
