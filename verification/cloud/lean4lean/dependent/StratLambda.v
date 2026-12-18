(** Introduction at a Kripke function candidate. The normalization
    witness is constructed under the actual binder. Its weakening
    supplies every prefix extension directly. This avoids inferring
    termination by deleting an unused variable from an application. *)
From Joint Require Export StratKArg EquationsConv.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_fin_lam {U G A b} :
  Fin U G A -> Fin U (A :: G) b -> Fin U G (VLam A b).
Proof.
  intros [n ha] [m hb]. exists (S (Nat.max n m)).
  apply (n_wh VRTC_rfl). apply n_lam.
  - exact (norm_mono ha (Nat.le_max_l n m)).
  - exact (norm_mono hb (Nat.le_max_r n m)).
Qed.

Lemma strat_val_lam {U G A b B} :
  SortedPiCancellation venv_empty -> wf U G ->
  has U G (VLam A b) (VForallE A B) ->
  Fin U G (VLam A b) ->
  (forall x, has U G x A -> Member U G A x ->
    Val U G (vinst0 B x) (vinst0 b x)) ->
  Val U G (VForallE A B) (VLam A b).
Proof.
  intros pi wg ht fin fib u R ty dec.
  inversion dec as
    [G1 P e i' T red ne fn eq
    |G1 P w T red fn eq
    |G1 P C D T red fn eq
    |G1 P C D k j S F T red fn hs ht' dom cod eq]; subst;
    pose proof (VWHNF_whRedS (@VWHNF_forallE venv_empty U vpat_empty G A B) red) as head.
  - subst e. inversion ne.
  - discriminate.
  - exact (proj2 (eq _) fin).
  - injection head as <- <-. apply eq. split; [exact fin |].
    intros x tx kx. destruct hs as [s [ha <-]]. destruct ht' as [v [hb lv]].
    pose proof (karg_member pi wg ha dom kx) as mx.
    pose proof (VHasType_app ht tx) as app.
    pose proof (VRTC_single (@VWHR_beta venv_empty U vpat_empty G A b x)) as beta.
    pose proof (val_red_inv pi wg app beta (fib x tx mx)) as r.
    pose proof (cod x tx kx) as out. rewrite <- lv in out.
    exact (r v _ (VIsDefEq_inst0 (VEnvWF_closed VEnvWF_empty) hb tx) out).
Qed.

Theorem strat_mem_lam {U G A B b u v} :
  SortedPiCancellation venv_empty -> wf U G ->
  has U G A (VSort u) -> has U (A :: G) B (VSort v) ->
  has U (A :: G) b B ->
  Member U G (VSort u) A -> Member U (A :: G) (VSort v) B ->
  Member U (A :: G) B b ->
  (forall D, wf U (D ++ G) -> forall x, has U (D ++ G) x (Shift D A) ->
    Member U (D ++ G) (Shift D A) x ->
    Member U (D ++ G) (vinst0 (under D B) x) (vinst0 (under D b) x)) ->
  Member U G (VForallE A B) (VLam A b).
Proof.
  intros pi wg ha hb ht ma mb mt fib D wd.
  destruct (val_sort wg (VIsDefEq_sort_r VEnvWF_empty wg ha)
    (member_local wg ma)) as [K d].
  pose proof (mem_norm (strat_cons wg ha) ht hb mb mt) as tb.
  destruct (strat_fin_lam (dec_fin d) tb) as [n nf].
  pose proof (@VCtxLiftN_zero (length D) D G eq_refl) as lift.
  pose proof (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) (VHasType_lam ha ht) lift) as typed.
  change (Val U (D ++ G) (VForallE (Shift D A) (under D B)) (VLam (Shift D A) (under D b))).
  apply (strat_val_lam pi wd typed).
  - exists n. exact (norm_weak nf lift).
  - intros x tx mx. exact (member_local wd (fib D wd x tx mx)).
Qed.

Print Assumptions strat_fin_lam.
Print Assumptions strat_val_lam.
Print Assumptions strat_mem_lam.
