(** A typed application of Direct that never commits its major.
    The executable threshold is exactly three, independently of how
    many active beta steps are left in the returned term. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream IndexedDecl IndexedHistory
  StratChain TypedIotaBridge NestedCore NestedPlan NestedStuck IotaRun
  IotaRunTyped WrappedRunPattern WrappedRunSound.
From Joint Require Import WrappedRunStuck DebtBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition wait n := pack ty n (EBVar 0).
Definition W n := bundle Maj n (VBVar 0).
Definition code n := redex lvl mot ret bottom (wait n).
Definition term n := VApp head (W n).

Lemma closed k : vclosedN k Maj.
Proof. unfold Maj,B,strat_bottom. cbn [vclosedN]. repeat split;lia. Qed.

Lemma readable n : read [] 1 (code n) = Some (term n).
Proof.
  assert (w : read [] 1 (wait n) = Some (W n))
    by exact (@reading [] 1 ty Maj n (EBVar 0) (VBVar 0) (fun _ => eq_refl) eq_refl).
  change (match read [] 1 (wait n) with Some x => Some (VApp head x) | None => None end = Some (term n)).
  now rewrite w.
Qed.

Lemma waiting n : profile ds [] g (wait n) (EBVar 0) 1.
Proof.
  intro k. unfold wait. rewrite one_batch. destruct k;reflexivity.
Qed.

Lemma major_run n k :
  whnf_method (checker (S k) ds []) g (wait n) = timed 1 k (EBVar 0).
Proof.
  pose proof (waiting n k) as r. rewrite expand_core in r.
  change (whnf_loop (whnf_round_limit NormalReduction) (checker k ds []) k ds [] g (wait n) =
    timed 1 k (EBVar 0)).
  unfold timed in r |- *. destruct (1 <=? k).
  - apply first_round. unfold whnf_round_step. now rewrite r.
  - unfold whnf_loop. destruct (whnf_round_limit NormalReduction);[reflexivity|].
    apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite r.
Qed.

Lemma unchanged n : profile ds [] g (code n) (code n) 2.
Proof.
  intros [|k];[reflexivity|].
  pose proof (@dispatch_step ds [] g (block_entries Direct) lvl eq_refl mot ret bottom
    (wait n) [] k) as h.
  change (core (S (S k)) ds [] g (code n) =
    (step <- core_reduce_recursor (checker (S k) ds []) (S k) ds g (code n) ;;
     match step with Some z => core (S k) ds [] g z | None => Accept (code n) end)) in h.
  rewrite h. pose proof (major_run n k) as r.
  unfold timed in *. replace (2 <=? S k) with (1 <=? k) by reflexivity. destruct (1 <=? k).
  - pose proof (@no_rule ds [] g (block_entries Direct) eq_refl lvl mot ret bottom (wait n) []
      _ (S k) (EBVar 0) 1 (VBVar 0) r eq_refl eq_refl) as a.
    change (core_reduce_recursor (checker (S k) ds []) (S k) ds g (code n) = Accept None) in a. now rewrite a.
  - pose proof (@short_major ds g (block_entries Direct) lvl mot ret bottom (wait n) []
      _ (S k) r) as a.
    change (core_reduce_recursor (checker (S k) ds []) (S k) ds g (code n) = Decline OutOfFuel) in a. now rewrite a.
Qed.

Theorem threshold n f :
  whnf f ds [] g (code n) = timed 3 f (code n).
Proof.
  pose proof (block_ok (single Direct) nil_ok) as formed.
  pose proof (@NestedPlan.stop ds [] g (code n) _ (unchanged n) eq_refl eq_refl) as p.
  rewrite (NestedPlan.public formed (block_entries Direct) p (readable n)). reflexivity.
Qed.

Lemma inside n x y : steps n x y -> steps n (VApp head x) (VApp head y).
Proof.
  induction 1 as [|n x z y c r ih];[constructor|].
  exact (then_step (demand [VLSucc VLZero] M m strat_bottom c) ih).
Qed.

Theorem normalize n : steps (S n) (term n) (WrappedRunStuck.term 0).
Proof. exact (inside (DebtBatch.path n (VBVar 0) closed)). Qed.

Lemma exact_steps E n k y : steps k (term n) y -> VWHNF E 0 pat ctx y ->
  k = S n /\ y = WrappedRunStuck.term 0.
Proof.
  intros r h. destruct (residual (normalize n) r h) as [l [-> rem]].
  inversion rem;subst;[now rewrite Nat.add_0_r|].
  exfalso. eapply (@terminal E). apply shape. eassumption.
Qed.

Section Typing.
Context {E:VEnv} (base:Base E false)
  (lookup:venv_constants E nameF = Some (fSig false 1 (VLParam 0))).

Lemma wait_typed n : VHasType E 0 ctx (W n) Maj.
Proof.
  exact (@DebtBatch.typed E 0 Maj VLZero closed
    (fun G => VHasType_app (tb base _) (strat_bottom_typed _ _ G)) ctx (VBVar 0) n
    (@VDF_bvar E 0 _ _ _ (VLookupZero Maj []))).
Qed.

Theorem typed n : VHasType E 0 ctx (term n) prop.
Proof.
  pose proof (@VHasType_const E 0 ctx nameF _ [VLSucc VLZero] lookup
    (Forall_cons (VLSucc VLZero) I (Forall_nil _)) eq_refl) as rec.
  pose proof (VHasType_app rec (VHasType_lam (VHasType_sort E 0 ctx VLZero I) (snd_typed base ctx))) as first.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero prop ctx)) as p.
  pose proof (VDF_defeqDF (VDF_symm (mot_beta base p (tc base p))) p) as minor_body.
  pose proof (VHasType_app first (VHasType_lam (VHasType_sort E 0 ctx VLZero I) minor_body)) as ready.
  pose proof (strat_bottom_typed E 0 ctx) as a. pose proof (wait_typed n) as b.
  pose proof (VHasType_app (VHasType_app ready a) b) as t.
  cbn in t. rewrite !vliftN_zero in t. exact (VDF_defeqDF (mot_beta base a b) t).
Qed.
End Typing.

Print Assumptions closed.
Print Assumptions readable.
Print Assumptions waiting.
Print Assumptions major_run.
Print Assumptions unchanged.
Print Assumptions threshold.
Print Assumptions inside.
Print Assumptions normalize.
Print Assumptions exact_steps.
Print Assumptions wait_typed.
Print Assumptions typed.
