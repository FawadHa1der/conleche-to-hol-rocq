(** Elimination from a Kripke function candidate. The member of a
    proposition has no computational obligation, even when its head
    type is a dependent product with an arbitrarily large domain. *)
From Joint Require Export StratKArg.
From Joint Require Import StratPositive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_zero_candidate {U G T u t} :
  wf U G -> has U G t T -> has U G T (VSort u) -> height U u = 0 ->
  Val U G T t.
Proof.
  intros wg ht ty zero v R ty' dec.
  pose proof (VIsDefEq_sort_r VEnvWF_empty wg ty) as wu.
  pose proof (strat_rank_zero wu zero) as z.
  pose proof (VDF_defeqDF (@VDF_sortDF venv_empty U G u VLZero wu I z) ty) as pt.
  pose proof (strat_empty_sort_unique wg ty' pt (repeat 1 U)) as vz.
  change (height U v = 0) in vz. rewrite vz in dec.
  assert (fin : Fin U G t) by (exists 0; exact (n_proof _ pt ht)).
  inversion dec; subst; try lia;
    match goal with H : CandEq _ (Fin _ _) |- _ => exact (proj2 (H _) fin) end.
Qed.

Lemma strat_apply_candidate {U G A B f a u v i R} :
  SortedPiCancellation venv_empty -> wf U G ->
  has U G A (VSort u) -> has U (A :: G) B (VSort v) ->
  has U G f (VForallE A B) -> has U G a A ->
  Member U G A a -> i = height U (VLIMax u v) ->
  Dec U G (VForallE A B) i R -> R f ->
  Val U G (vinst0 B a) (VApp f a).
Proof.
  intros pi wg ha hb hf hx mx level dec val.
  pose proof (VIsDefEq_inst0 (VEnvWF_closed VEnvWF_empty) hb hx) as out.
  change (has U G (vinst0 B a) (VSort v)) in out.
  inversion dec as
    [G1 P e i' T red ne fin eq
    |G1 P w T red fin eq
    |G1 P C D T red fin eq
    |G1 P C D k j S F T red fin hs ht dom cod eq]; subst;
    pose proof (VWHNF_whRedS (@VWHNF_forallE venv_empty U vpat_empty G A B) red) as head.
  - subst e. inversion ne.
  - discriminate.
  - injection head as <- <-.
    apply (strat_zero_candidate wg (VHasType_app hf hx) out).
    match goal with h : 0 = height _ _ |- _ =>
      unfold height in h; cbn [vlevel_eval] in h
    end.
    unfold height. destruct (vlevel_eval (repeat 1 U) v);
      [reflexivity |unfold vlevel_imax_nat in *; lia].
  - injection head as <- <-.
    destruct hs as [s [ta <-]]. destruct ht as [t [tb ht]].
    pose proof (member_karg ta dom mx) as arg.
    pose proof (proj2 (proj1 (eq f) val) a hx arg) as res.
    intros w Q wt code.
    pose proof (strat_empty_sort_unique wg wt
      (VIsDefEq_inst0 (VEnvWF_closed VEnvWF_empty) tb hx) (repeat 1 U)) as ww.
    change (height U w = height U t) in ww. rewrite ww, ht in code.
    exact (proj1 (dec_unique pi wg (ex_intro _ w wt) (cod a hx arg) code _) res).
Qed.

Print Assumptions strat_zero_candidate.
Print Assumptions strat_apply_candidate.

From Joint Require Import EquationsComputable.

Lemma strat_apply_local {U G A B f a u v} :
  SortedPiCancellation venv_empty -> wf U G ->
  has U G A (VSort u) -> has U (A :: G) B (VSort v) ->
  has U G f (VForallE A B) -> has U G a A ->
  Member U G A a ->
  Val U G (VSort (VLIMax u v)) (VForallE A B) ->
  Val U G (VForallE A B) f -> Val U G (vinst0 B a) (VApp f a).
Proof.
  intros pi wg ha hb hf hx mx tp val.
  pose proof (VHasType_forallE ha hb) as hp.
  destruct (val_sort wg (VIsDefEq_sort_r VEnvWF_empty wg hp) tp) as [R code].
  exact (strat_apply_candidate pi wg ha hb hf hx mx eq_refl code (val _ _ hp code)).
Qed.

Theorem strat_mem_app {U G A B f a u v} :
  SortedPiCancellation venv_empty -> wf U G ->
  has U G A (VSort u) -> has U (A :: G) B (VSort v) ->
  has U G f (VForallE A B) -> has U G a A ->
  Member U G (VSort (VLIMax u v)) (VForallE A B) ->
  Member U G (VForallE A B) f -> Member U G A a ->
  Member U G (vinst0 B a) (VApp f a).
Proof.
  intros pi wg ha hb hf hx mp mf mx D wd.
  pose proof (@VCtxLiftN_zero (length D) D G eq_refl) as lift.
  pose proof (VEnvWF_closed VEnvWF_empty) as cl.
  pose proof (VIsDefEq_weakN cl hb (VCtxLiftN_succ A lift)) as underB.
  unfold Shift. unfold vinst0. rewrite vliftN_vinst_hi by apply Nat.le_refl.
  rewrite Nat.sub_0_r.
  exact (strat_apply_local pi wd (strat_shift_type D ha) underB
    (VIsDefEq_weakN cl hf lift) (VIsDefEq_weakN cl hx lift)
    (@member_prefix U G A a D mx) (mp D wd) (mf D wd)).
Qed.

Print Assumptions strat_mem_app.
