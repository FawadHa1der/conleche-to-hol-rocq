(** An actual open, typed obstruction to extending the projection
    theorem to all readable inputs. With a neutral major the public
    checker returns the original application even after reducing its
    major internally. LeanPort's active VWHRed takes those steps. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream IndexedDecl IndexedHistory
  StratChain TypedIotaBridge NestedCore NestedPlan NestedStuck IotaRun
  IotaRunTyped WrappedRunPattern WrappedRunSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ds := block Direct.
Definition ty := EApp Singleton.B bottom.
Definition g := push_binding empty_context ty None.
Definition mot := ELam ix BDefault Singleton.prop
  (ELam Singleton.major BDefault (EApp Singleton.B (EBVar 0)) Singleton.prop).
Definition ret := ELam field BDefault Singleton.prop (EBVar 0).
Definition lvl := LSucc LZero.
Fixpoint wait n := match n with
  | 0 => EBVar 0
  | S k => EApp idMajor (wait k)
  end.
Definition code n := redex lvl mot ret bottom (wait n).
Definition ctx := [Maj].
Definition M := VLam prop (VLam (VApp B (VBVar 0)) prop).
Definition m := VLam prop (VBVar 0).
Fixpoint W n := match n with
  | 0 => VBVar 0
  | S k => VApp (VLam Maj (VBVar 0)) (W k)
  end.
Definition head := partial [VLSucc VLZero] M m strat_bottom.
Definition term n := VApp head (W n).

Lemma readable n : read [] 1 (code n) = Some (term n).
Proof.
  assert (w : read [] 1 (wait n) = Some (W n)).
  { induction n;[reflexivity|]. cbn [wait read]. now rewrite IHn. }
  change (match read [] 1 (wait n) with Some x => Some (VApp head x) | None => None end = Some (term n)).
  now rewrite w.
Qed.

Lemma waiting n : profile ds [] g (wait n) (EBVar 0) n.
Proof.
  induction n;intros [|k];[reflexivity|reflexivity|reflexivity|exact (IHn k)].
Qed.

Lemma major_run n k :
  whnf_method (checker (S k) ds []) g (wait n) = timed n k (EBVar 0).
Proof.
  pose proof (waiting n k) as r. rewrite expand_core in r.
  change (whnf_loop (whnf_round_limit NormalReduction) (checker k ds []) k ds [] g (wait n) =
    timed n k (EBVar 0)).
  unfold timed in r |- *. destruct (n <=? k).
  - apply first_round. unfold whnf_round_step. now rewrite r.
  - unfold whnf_loop. destruct (whnf_round_limit NormalReduction);[reflexivity|].
    apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite r.
Qed.

Lemma unchanged n : profile ds [] g (code n) (code n) (S n).
Proof.
  intros [|k];[reflexivity|].
  pose proof (@dispatch_step ds [] g (block_entries Direct) lvl eq_refl mot ret bottom
    (wait n) [] k) as h.
  change (core (S (S k)) ds [] g (code n) =
    (step <- core_reduce_recursor (checker (S k) ds []) (S k) ds g (code n) ;;
     match step with Some z => core (S k) ds [] g z | None => Accept (code n) end)) in h.
  rewrite h. pose proof (major_run n k) as r.
  unfold timed in *. cbn [Nat.leb]. destruct (n <=? k).
  - pose proof (@no_rule ds [] g (block_entries Direct) eq_refl lvl mot ret bottom (wait n) []
      _ (S k) (EBVar 0) 1 (VBVar 0) r eq_refl eq_refl) as a.
    change (core_reduce_recursor (checker (S k) ds []) (S k) ds g (code n) = Accept None) in a. now rewrite a.
  - pose proof (@short_major ds g (block_entries Direct) lvl mot ret bottom (wait n) []
      _ (S k) r) as a.
    change (core_reduce_recursor (checker (S k) ds []) (S k) ds g (code n) = Decline OutOfFuel) in a. now rewrite a.
Qed.

Theorem threshold n f :
  whnf f ds [] g (code n) = timed (S (S n)) f (code n).
Proof.
  pose proof (block_ok (single Direct) nil_ok) as formed.
  pose proof (@NestedPlan.stop ds [] g (code n) _ (unchanged n) eq_refl eq_refl) as p.
  rewrite (NestedPlan.public formed (block_entries Direct) p (readable n)). reflexivity.
Qed.

Lemma single_step n : contract (term (S n)) (term n).
Proof.
  unfold term,head. apply demand. cbn [W].
  pose proof (beta Maj (VBVar 0) (W n)) as h. cbn in h. now rewrite vliftN_zero in h.
Qed.

Lemma terminal E : VWHNF E 0 pat ctx (term 0).
Proof.
  intros y r. apply shape in r.
  unfold term,head in r. cbn [W] in r. inversion r;subst.
  - eapply partial_stuck; eassumption.
  - match goal with h : contract (VBVar _) _ |- _ => inversion h end.
Qed.

Lemma normalize n : steps n (term n) (term 0).
Proof. induction n; [constructor|exact (then_step (single_step n) IHn)]. Qed.

Theorem exact_steps E n k y : steps k (term n) y -> VWHNF E 0 pat ctx y ->
  k = n /\ y = term 0.
Proof.
  intros r h. destruct (residual (normalize n) r h) as [l [-> rem]].
  inversion rem;subst;[now rewrite Nat.add_0_r|].
  exfalso. eapply (@terminal E). apply shape. eassumption.
Qed.

Example actual :
  check_defeq 18 ds [] g (code 3) (code 0) = Accept tt /\
  whnf 5 ds [] g (code 3) = Accept (code 3) /\
  whnf 4 ds [] g (code 3) = Decline OutOfFuel.
Proof. repeat split; reflexivity. Qed.

Section Typing.
Context {E:VEnv} (base:Base E false)
  (lookup:venv_constants E nameF = Some (fSig false 1 (VLParam 0))).

Lemma wait_typed n : VHasType E 0 ctx (W n) Maj.
Proof.
  induction n; [exact (@VDF_bvar E 0 _ _ _ (VLookupZero Maj []))|].
  exact (VHasType_app (VHasType_lam (VHasType_app (tb base _) (strat_bottom_typed _ _ _))
    (@VDF_bvar E 0 _ _ _ (VLookupZero Maj ctx))) IHn).
Qed.

Lemma snd_typed G : VHasType E 0 (prop::G) (VLam (VApp B (VBVar 0)) prop)
    (VForallE (VApp B (VBVar 0)) (VSort (VLSucc VLZero))).
Proof.
  exact (VHasType_lam (VHasType_app (tb base _) (@VDF_bvar E 0 _ _ _ (VLookupZero prop G)))
    (VHasType_sort E 0 _ VLZero I)).
Qed.

Lemma mot_beta G x t : VHasType E 0 G x prop -> VHasType E 0 G t (VApp B x) ->
  VIsDefEq E 0 G (VApp (VApp M x) t) prop (VSort (VLSucc VLZero)).
Proof.
  intros p q. pose proof (VDF_beta (snd_typed G) p) as a. cbn in a.
  rewrite vliftN_zero in a.
  exact (VDF_trans (VDF_appDF a q) (VDF_beta (VHasType_sort E 0 _ VLZero I) q)).
Qed.

Theorem typed n : VHasType E 0 ctx (term n) prop.
Proof.
  pose proof (@VHasType_const E 0 ctx nameF _ [VLSucc VLZero] lookup
    (Forall_cons (VLSucc VLZero) I (Forall_nil _)) eq_refl) as rec.
  pose proof (VHasType_app rec (VHasType_lam (VHasType_sort E 0 ctx VLZero I) (snd_typed ctx))) as first.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero prop ctx)) as p.
  pose proof (VDF_defeqDF (VDF_symm (mot_beta p (tc base p))) p) as minor_body.
  pose proof (VHasType_app first (VHasType_lam (VHasType_sort E 0 ctx VLZero I) minor_body)) as ready.
  pose proof (strat_bottom_typed E 0 ctx) as a. pose proof (wait_typed n) as b.
  pose proof (VHasType_app (VHasType_app ready a) b) as t.
  cbn in t. rewrite !vliftN_zero in t. exact (VDF_defeqDF (mot_beta a b) t).
Qed.
End Typing.

Theorem mismatch :
  attempt 2 Direct true = Accept ds /\
  exists E, rebuild ds = Some E /\ SingletonBridge.sound E /\ VCtxWF E 0 ctx /\
    VWHNF E 0 pat ctx (term 0) /\
    forall n, read [] 1 (code (S n)) = Some (term (S n)) /\
      (forall f, whnf f ds [] g (code (S n)) = timed (3+n) f (code (S n))) /\
      ~ VWHNF E 0 pat ctx (term (S n)) /\
      VWHRedS E 0 pat ctx (term (S n)) (term 0) /\
      VIsDefEq E 0 ctx (term (S n)) (term 0) prop.
Proof.
  assert (ok : attempt 2 Direct true = Accept ds) by reflexivity.
  split; [exact ok|].
  destruct (@PrefixMatchBridge.admitted (single Direct) 2 [] [] venv_empty
    [recAt Direct true] ds start ok) as (E & cert & _ & _ & rb & _ & good).
  pose proof (block_ok (single Direct) nil_ok) as form.
  pose proof (block_entries Direct) as hit.
  destruct (recorded form cert hit) as [base [lookup _]].
  assert (valid : VCtxWF E 0 ctx)
    by exact (vctx_cons (G:=[]) I (VHasType_app (tb base _) (strat_bottom_typed _ _ _))).
  exists E. split;[exact rb|]. split; [exact good|]. split; [exact valid|].
  split; [apply terminal|]. intro n.
  split; [apply readable|]. split;[apply threshold|]. split.
  - intro normal. exact (normal _ (proj2 (shape E 0 ctx _ _) (single_step n))).
  - pose proof (proj2 (path E 0 ctx _ _) (ex_intro _ _ (normalize (S n)))) as seq.
    exact (conj seq (preserve form cert hit valid seq (typed base lookup _))).
Qed.

Print Assumptions readable.
Print Assumptions waiting.
Print Assumptions major_run.
Print Assumptions unchanged.
Print Assumptions threshold.
Print Assumptions single_step.
Print Assumptions terminal.
Print Assumptions normalize.
Print Assumptions exact_steps.
Print Assumptions actual.
Print Assumptions wait_typed.
Print Assumptions snd_typed.
Print Assumptions mot_beta.
Print Assumptions typed.
Print Assumptions mismatch.
