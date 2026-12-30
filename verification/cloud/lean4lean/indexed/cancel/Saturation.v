(** How much can closed axioms change definitional equality? On old
    expressions in an old context, one polymorphic constant captures
    every effect of any finite sequence of fresh axioms, even with
    interleaved transparent definitions. This concerns declarative
    extensions. It assumes no completeness of the executable checker. *)
From Cancel Require Export Conservativity.
From LeanPort Require Import PatternConfluence InjectivityPreservation EnvDeclTheory.
From Joint Require Import PureMoreTransport.
From Reach Require Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** With [defs = false] only fresh constant signatures are allowed.
    Later signatures may depend on earlier ones. *)
Inductive Chain (A : VEnv) (defs : bool) : VEnv -> Prop :=
| initial : Chain A defs A
| axiom_step E c ci F :
    Chain A defs E -> VConstantWF E ci ->
    venv_add_const E c ci = Some F -> Chain A defs F
| definition_step E dv F :
    defs = true -> Chain A defs E -> VDefValWF E dv ->
    venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
    Chain A defs (venv_add_defeq F (vdef_to_defeq dv)).

Lemma chain_valid A defs E : VEnvWF A -> Chain A defs E ->
  VEnvWF E /\ venv_ordered A E.
Proof.
  intros wf ch. induction ch as [|E c ci F _ [we ord] ty add|E dv F _ _ [we ord] ty add].
  - exact (conj wf (venv_ordered_refl _)).
  - exact (conj (@VEnvWF_add_const E c ci F we ty add) (venv_ordered_trans ord (ac_ord add))).
  - exact (conj (ad_wf2 we ty add) (venv_ordered_trans ord (ad_ord add))).
Qed.

Definition old (A : VEnv) (x : VExpr) :=
  forall c, venv_constants A c = None -> vexpr_no_const c x.

Lemma still_old A E c : venv_ordered A E -> venv_constants E c = None ->
  venv_constants A c = None.
Proof.
  intros [keep _] none. destruct (venv_constants A c) eqn:h; [|reflexivity].
  now rewrite (keep _ _ h) in none.
Qed.

Lemma keep_context c idx G D : Forall (vexpr_no_const c) G ->
  erase_c_ctx c idx (G ++ D) = G ++ erase_c_ctx c idx D.
Proof.
  induction 1 as [|X G hx _ ih]; [reflexivity|].
  cbn. now rewrite (erase_c_no_const _ _ hx), ih.
Qed.

(** Peeling a constant can grow the tail of the local context. The
    original context is the newest segment and stays literally fixed. *)
Theorem chain_to_context A defs E U G x y T :
  VEnvWF A -> VCtxWF A U G -> old A x -> old A y -> old A T ->
  Chain A defs E -> forall D,
    VCtxWF E U (G ++ D) -> VIsDefEq E U (G ++ D) x y T ->
    exists H, VCtxWF A U (G ++ H) /\ VIsDefEq A U (G ++ H) x y T.
Proof.
  intros wf wg ox oy ot ch.
  induction ch as [|E c ci F ch ih ty add|E dv F _ ch ih ty add]; intros D wd eq.
  - now exists D.
  - destruct (chain_valid wf ch) as [we ord].
    pose proof (still_old ord (ac_none add)) as absent.
    destruct (abstract_eq we ty add wd eq) as (d&vs&_&_&_&_&_&_&wh&h).
    rewrite (keep_context _ D (VCtxWF_no_const wf absent wg)), <- app_assoc in wh,h.
    rewrite (erase_c_no_const _ _ (ox _ absent)), (erase_c_no_const _ _ (oy _ absent)),
      (erase_c_no_const _ _ (ot _ absent)) in h.
    exact (ih _ wh h).
  - destruct (chain_valid wf ch) as [we ord].
    pose proof (still_old ord (ac_none add)) as absent.
    pose proof (ad_forward_ctx we ty add wd) as wh.
    pose proof (ad_forward we ty add eq) as h.
    assert (same : map (vunfold_const (vdv_name dv) (vdv_value dv)) G = G).
    { transitivity (map (fun x => x) G); [|apply map_id]. apply map_ext_in. intros a i.
      apply vunfold_const_no_const. exact ((proj1 (Forall_forall _ _)
        (VCtxWF_no_const wf absent wg)) _ i). }
    rewrite map_app,same in wh,h.
    rewrite (vunfold_const_no_const _ (ox _ absent)), (vunfold_const_no_const _ (oy _ absent)),
      (vunfold_const_no_const _ (ot _ absent)) in h.
    exact (ih _ wh h).
Qed.

Lemma instantiate_tail G D a T : VCtxClosed G ->
  VCtxInstN D a T (length G) (G ++ T :: D) (G ++ D).
Proof.
  induction G as [|A G ih]; intro cg.
  - apply VCtxInstN_zero.
  - pose proof (@VCtxInstN_succ D a T (length G) (G ++ T :: D) (G ++ D) A
      (ih (proj1 cg))) as step.
    now rewrite (@vclosedN_vinst_eq A a (length G) (proj2 cg)) in step.
Qed.

Lemma tail_wf A U G D : VCtxWF A U (G ++ D) -> VCtxWF A U D.
Proof.
  induction G as [|B G ih]; [exact (fun h => h)|].
  intro h. exact (ih (proj1 h)).
Qed.

Lemma fill_domain E U D X u : VEnvWF E -> filled E -> VCtxWF E U D ->
  VHasType E U D X (VSort u) -> exists a, VHasType E U D a X.
Proof.
  intros wf fill wd tx.
  destruct (fill U u (VIsDefEq_sort_r wf wd tx)) as [z tz].
  pose proof (VHasType_app (VIsDefEq_weak0 D (VEnvWF_closed wf) tz) tx) as h.
  change (vinst0 (VBVar 0) X) with (vliftN 0 0 X) in h.
  rewrite vliftN_zero in h. eexists. exact h.
Qed.

(** The opposite transport needs only substitution, even if the local
    variables of D depend on one another. It preserves the exact type. *)
Theorem drop_tail E U G D x y T : VEnvWF E -> filled E -> VCtxClosed G ->
  vclosedN (length G) x -> vclosedN (length G) y -> vclosedN (length G) T ->
  VCtxWF E U (G ++ D) -> VIsDefEq E U (G ++ D) x y T -> VIsDefEq E U G x y T.
Proof.
  intros wf fill cg cx cy ct. induction D as [|X D ih]; intros wh eq.
  - now rewrite app_nil_r in eq.
  - destruct (@tail_wf E U G (X::D) wh) as [wd [u tx]].
    destruct (fill_domain wf fill wd tx) as [a ta].
    pose proof (instantiate_tail D a X cg) as inst.
    pose proof (VIsDefEq_instN (VEnvWF_closed wf) ta eq inst) as low.
    rewrite (@vclosedN_vinst_eq x _ _ cx), (@vclosedN_vinst_eq y _ _ cy),
      (@vclosedN_vinst_eq T _ _ ct) in low.
    exact (ih (wf_instantiate _ _ _ _ _ _ _ _ (VEnvWF_closed wf) ta inst wh) low).
Qed.

Theorem context_to_filled A E U G x y T : VEnvWF A -> VEnvWF E ->
  venv_ordered A E -> filled E -> VCtxWF A U G ->
  vclosedN (length G) x -> vclosedN (length G) y -> vclosedN (length G) T ->
  (exists H, VCtxWF A U (G ++ H) /\ VIsDefEq A U (G ++ H) x y T) ->
  VIsDefEq E U G x y T.
Proof.
  intros wf we ord fill wg cx cy ct (H&wh&eq).
  apply (@drop_tail E U G H x y T we fill (VCtxWF_closed (VEnvWF_closed wf) wg) cx cy ct).
  - exact (@theory_context A E U _ (fun _ _ _ _ _ h => VEnvOrdered_preserve_VIsDefEq ord h) wh).
  - exact (VEnvOrdered_preserve_VIsDefEq ord eq).
Qed.

(** This transport works even if the source G is nonempty. No typing
    in A and no injectivity in any of the three theories is needed. *)
Theorem transfer A F E defs U G x y T :
  VEnvWF A -> Chain A defs F -> VEnvWF E -> venv_ordered A E -> filled E ->
  VCtxWF A U G -> old A x -> old A y -> old A T ->
  VIsDefEq F U G x y T -> VIsDefEq E U G x y T.
Proof.
  intros wf ch we ord fill wg ox oy ot eq.
  destruct (chain_valid wf ch) as [wF toF].
  pose proof (@theory_context A F U G
    (fun _ _ _ _ _ h => VEnvOrdered_preserve_VIsDefEq toF h) wg) as wG.
  destruct (VIsDefEq_closedN (VEnvWF_closed wF) eq
    (VCtxWF_closed (VEnvWF_closed wF) wG)) as [cx [cy ct]].
  apply (context_to_filled wf we ord fill wg cx cy ct).
  apply (@chain_to_context A defs F U G x y T wf wg ox oy ot ch []).
  - now rewrite app_nil_r.
  - now rewrite app_nil_r.
Qed.

Lemma omega_filled : filled Omega.E.
Proof.
  intros U u wu. exists (VConst Omega.key [u]).
  exact (omega_at (venv_add_const_lookup_self _ _ _ Omega.add) wu).
Qed.

Lemma omega_chain defs : Chain model defs Omega.E.
Proof. exact (axiom_step (initial model defs) Omega.validity Omega.add). Qed.

(** For [false], the right side allows fresh axioms only. For [true],
    it also allows definitions. Both give exactly the same extension
    of definitional equality on the original language. *)
Theorem saturated defs U G x y T :
  VCtxWF model U G -> old model x -> old model y -> old model T ->
  (VIsDefEq Omega.E U G x y T <->
    exists F, Chain model defs F /\ VIsDefEq F U G x y T).
Proof.
  intros wg ox oy ot. split.
  - intro eq. exists Omega.E. exact (conj (omega_chain defs) eq).
  - intros (F&ch&eq).
    exact (transfer Retract.wf ch Omega.wf (ac_ord Omega.add) omega_filled wg ox oy ot eq).
Qed.

Theorem context_iff U G x y T :
  VCtxWF model U G -> old model x -> old model y -> old model T ->
  vclosedN (length G) x -> vclosedN (length G) y -> vclosedN (length G) T ->
  (VIsDefEq Omega.E U G x y T <->
    exists H, VCtxWF model U (G ++ H) /\ VIsDefEq model U (G ++ H) x y T).
Proof.
  intros wg ox oy ot cx cy ct. split.
  - intro eq.
    apply (@chain_to_context model false Omega.E U G x y T Retract.wf wg ox oy ot (omega_chain false) []).
    + rewrite app_nil_r. exact (@theory_context model Omega.E U G
        (fun _ _ _ _ _ h => VEnvOrdered_preserve_VIsDefEq (ac_ord Omega.add) h) wg).
    + now rewrite app_nil_r.
  - exact (context_to_filled Retract.wf Omega.wf (ac_ord Omega.add) omega_filled wg cx cy ct).
Qed.

Lemma original_terms U x T : VHasType model U [] x T -> old model x /\ old model T.
Proof.
  intro tx. split; intros c absent;
    destruct (VEnvWF_no_const Retract.wf absent) as [cs ds];
    destruct (VIsDefEq_no_const absent cs ds (Forall_nil _) tx) as [ox [_ ot]];
    assumption.
Qed.

Theorem closed_terms defs U x y T :
  VHasType model U [] x T -> VHasType model U [] y T ->
  (VIsDefEq Omega.E U [] x y T <->
   exists F, Chain model defs F /\ VIsDefEq F U [] x y T).
Proof.
  intros tx ty. destruct (original_terms tx) as [ox ot].
  exact (@saturated defs U [] x y T I ox (proj1 (original_terms ty)) ot).
Qed.

Theorem all_extensions_iff defs : DefEqInjectivity model <->
  forall F, Chain model defs F -> conservative model F.
Proof.
  rewrite conservative_iff. split.
  - intros back F ch U x y T tx ty eq.
    exact (back _ _ _ _ tx ty (proj2 (closed_terms defs tx ty)
      (ex_intro _ F (conj ch eq)))).
  - intro all. exact (all _ (omega_chain defs)).
Qed.

Print Assumptions chain_valid.
Print Assumptions still_old.
Print Assumptions keep_context.
Print Assumptions chain_to_context.
Print Assumptions instantiate_tail.
Print Assumptions tail_wf.
Print Assumptions fill_domain.
Print Assumptions drop_tail.
Print Assumptions context_to_filled.
Print Assumptions transfer.
Print Assumptions omega_filled.
Print Assumptions omega_chain.
Print Assumptions saturated.
Print Assumptions context_iff.
Print Assumptions original_terms.
Print Assumptions closed_terms.
Print Assumptions all_extensions_iff.
