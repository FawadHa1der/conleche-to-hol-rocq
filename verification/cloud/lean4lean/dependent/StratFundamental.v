(** The fundamental theorem for unary Kripke computability. All source
    substitutions below are typed in the pinned calculus. Their components
    belong to the candidate of the substituted variable type. Ordinary
    conversion of types is handled after substitution, using candidate
    coherence. No inverse weakening or generalized confluence is used. *)
From Joint Require Export StratApply StratLambda SepMemPi.
From Joint Require Import SubjectRaise.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record StratSub (U : nat) (G : list VExpr) (s : VSubst) (L : list VExpr) := {
  strat_wf : wf U G;
  strat_typed : VCtxSubstEq venv_empty U G s s L;
  strat_entries : forall i A, VLookup L i A -> Member U G (vsubst s A) (s i)
}.

Lemma strat_sub_type {U G s L e A b} :
  StratSub U G s L -> VHasTypeStrong venv_empty U L e A b ->
  has U G (vsubst s e) (vsubst s A).
Proof.
  intros sub h. exact (VIsDefEq_substDF VEnvWF_empty (strat_wf sub)
    (strat_typed sub) (VHasTypeStrong_hasType h)).
Qed.

Lemma strat_sub_cons {U G s L A u x} :
  StratSub U G s L -> has U L A (VSort u) ->
  has U G x (vsubst s A) -> Member U G (vsubst s A) x ->
  StratSub U G (vsubst_cons s x) (A :: L).
Proof.
  intros sub ha tx mx. constructor.
  - exact (strat_wf sub).
  - exact (VCtxSubstEq_cons_explicit (strat_typed sub) ha tx).
  - intros i B lk. inversion lk; subst; rewrite vlift_vsubst.
    + exact mx.
    + exact (strat_entries sub H3).
Qed.

Lemma strat_sub_raise {U G s L} (D : list VExpr) :
  StratSub U G s L -> wf U (D ++ G) -> StratSub U (D ++ G) (raiseSub D s) L.
Proof.
  intros sub wd. constructor; [exact wd |exact (raiseSub_wf D (strat_typed sub)) |].
  intros i A lk. rewrite raiseSub_eq.
  exact (member_prefix (D := D) (strat_entries sub lk)).
Qed.

Lemma strat_sub_bind {U G s L A u} :
  StratSub U G s L -> has U L A (VSort u) ->
  StratSub U (vsubst s A :: G) (vsubst_lift s) (A :: L).
Proof.
  intros sub ha.
  pose proof (VIsDefEq_substDF VEnvWF_empty (strat_wf sub) (strat_typed sub) ha) as ta.
  pose proof (strat_cons (strat_wf sub) ta) as wg.
  pose proof (@strat_sub_raise U G s L [vsubst s A] sub wg) as up.
  pose proof (@VHasType_bvar venv_empty U (vsubst s A :: G) 0 _ (VLookupZero _ G)) as x.
  assert (mem : Member U (vsubst s A :: G) (vlift (vsubst s A)) (VBVar 0)).
  { apply (mem_reflect wg x). exists 0. constructor. }
  assert (tx : has U (vsubst s A :: G) (VBVar 0) (vsubst (raiseSub [vsubst s A] s) A)).
  { rewrite raiseSub_eq. exact x. }
  exact (strat_sub_cons up ha tx (ltac:(rewrite raiseSub_eq; exact mem))).
Qed.

Lemma strat_sub_test {U G s L A u} (D : list VExpr) (x : VExpr) :
  StratSub U G s L -> has U L A (VSort u) -> wf U (D ++ G) ->
  has U (D ++ G) x (Shift D (vsubst s A)) ->
  Member U (D ++ G) (Shift D (vsubst s A)) x ->
  StratSub U (D ++ G) (vsubst_cons (raiseSub D s) x) (A :: L).
Proof.
  intros sub ha wd tx mx.
  apply (strat_sub_cons (strat_sub_raise (D:=D) sub wd) ha); rewrite raiseSub_eq; assumption.
Qed.

Lemma strat_sub_id {U G} :
  wf U G -> StratSub U G vsubst_id G.
Proof.
  intros wg. constructor; [exact wg |exact (VCtxSubstEq_id (VEnvWF_closed VEnvWF_empty) wg) |].
  intros i A lk. rewrite vsubst_id_eq. apply (mem_reflect wg (VDF_bvar lk)).
  exists 0. constructor.
Qed.

Theorem strat_fundamental U L e T b :
  SortedPiCancellation venv_empty -> VHasTypeStrong venv_empty U L e T b ->
  forall G s, StratSub U G s L -> Member U G (vsubst s T) (vsubst s e).
Proof.
  intros pi h. induction h as
    [L i A u hl wu ha iha
    |L l l' wl wl' eq
    |L c ci ls u hc
    |L A B f a u v wu wv ha iha hb ihb hp ihp hf ihf hx ihx ht iht
    |L A B e u v wu wv ha iha hb ihb he ihe hp ihp
    |L A B u v wu wv ha iha hb ihb
    |L e A h ih
    |L e A B u wu eq ha iha hb ihb he ihe];
    intros G s sub; pose proof (strat_wf sub) as wg.
  - exact (strat_entries sub hl).
  - pose proof (@VDF_sortDF venv_empty U G (VLSucc l) (VLSucc l') wl wl'
      (vlevel_succ_congr eq)) as conv.
    exact (mem_conv pi wg (VHasType_sort _ _ _ _ wl) (ex_intro _ _ conv)
      (VHasType_sort _ _ _ (VLSucc l) wl) (mem_sort wg (u := VLSucc l) wl)
      (mem_sort wg wl)).
  - discriminate.
  - pose proof (strat_sub_bind sub (VHasTypeStrong_hasType ha)) as up.
    rewrite vsubst_vinst.
    exact (strat_mem_app pi wg (strat_sub_type sub ha) (strat_sub_type up hb)
      (strat_sub_type sub hf) (strat_sub_type sub hx)
      (ihp _ _ sub) (ihf _ _ sub) (ihx _ _ sub)).
  - pose proof (strat_sub_bind sub (VHasTypeStrong_hasType ha)) as up.
    cbn [vsubst]. apply (strat_mem_lam pi wg (strat_sub_type sub ha)
      (strat_sub_type up hb) (strat_sub_type up he)
      (iha _ _ sub) (ihb _ _ up) (ihe _ _ up)).
    intros D wd x tx mx. unfold under. rewrite !raiseSub_inst.
    exact (ihe _ _ (strat_sub_test (D:=D) (x:=x) sub (VHasTypeStrong_hasType ha) wd tx mx)).
  - pose proof (strat_sub_bind sub (VHasTypeStrong_hasType ha)) as up.
    cbn [vsubst]. apply (mem_pi pi wg (strat_sub_type sub ha)
      (strat_sub_type up hb) (iha _ _ sub) (ihb _ _ up)).
    intros D wd x tx mx. unfold under. rewrite raiseSub_inst.
    exact (ihb _ _ (strat_sub_test (D:=D) (x:=x) sub (VHasTypeStrong_hasType ha) wd tx mx)).
  - exact (ih _ _ sub).
  - pose proof (VIsDefEq_substDF VEnvWF_empty wg (strat_typed sub)
      (VIsDefEqStrong_defeq eq)) as cast.
    exact (mem_conv pi wg (strat_sub_type sub he) (ex_intro _ u cast)
      (strat_sub_type sub ha) (iha _ _ sub) (ihe _ _ sub)).
Qed.

Corollary strat_member {U G e A} :
  SortedPiCancellation venv_empty -> wf U G -> has U G e A -> Member U G A e.
Proof.
  intros pi wg h.
  pose proof (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong VEnvWF_empty wg h))) as sh.
  pose proof (strat_fundamental pi sh (strat_sub_id wg)) as mem.
  now rewrite !vsubst_id_eq in mem.
Qed.

Theorem strat_finite : SortedPiCancellation venv_empty -> FiniteNormalization.
Proof.
  intros pi U G x wg [A tx]. destruct (VIsDefEq_isType VEnvWF_empty wg tx) as [u ta].
  exact (mem_norm wg tx ta (strat_member pi wg ta) (strat_member pi wg tx)).
Qed.

Print Assumptions strat_sub_bind.
Print Assumptions strat_fundamental.
Print Assumptions strat_member.
Print Assumptions strat_finite.
