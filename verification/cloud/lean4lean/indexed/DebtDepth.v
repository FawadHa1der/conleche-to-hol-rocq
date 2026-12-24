(** Converse separation: a typed term already in active normal
    form can require arbitrarily high public fuel to return itself. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream IndexedDecl IndexedHistory
  StratChain TypedIotaBridge NestedCore NestedPlan NestedStuck IotaRun
  IotaRunTyped WrappedRunPattern WrappedRunStuck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition motive := ELam ix BDefault Singleton.prop
  (ELam Singleton.major BDefault (EApp Singleton.B (EBVar 0)) ty).
Definition branch := ELam field BDefault Singleton.prop (TypedIotaBridge.major bottom).
Definition M := VLam prop (VLam (VApp B (VBVar 0)) Maj).
Definition m := VLam prop (VApp C strat_bottom).
Definition head := partial [VLZero] M m strat_bottom.
Fixpoint code n := match n with
  | 0 => EBVar 0
  | S k => redex LZero motive branch bottom (code k)
  end.
Fixpoint term n := match n with
  | 0 => VBVar 0
  | S k => VApp head (term k)
  end.

Lemma readable n : read [] 1 (code n) = Some (term n).
Proof.
  induction n;[reflexivity|].
  change (match read [] 1 (code n) with Some x => Some (VApp head x) | None => None end = Some (term (S n))).
  now rewrite IHn.
Qed.

Lemma miss n : field_at (code n) = None.
Proof. destruct n;reflexivity. Qed.

Lemma quiet n : core_reduce_native (code n) = Accept None /\ core_unfold ds [] (code n) = Accept None.
Proof. destruct n;split;reflexivity. Qed.

Lemma waiting n : profile ds [] g (code n) (code n) n.
Proof.
  induction n;[intro k;reflexivity|].
  intros [|k];[reflexivity|].
  pose proof (@dispatch_step ds [] g (block_entries Direct) LZero eq_refl motive branch bottom
    (code n) [] k) as h.
  change (core (S (S k)) ds [] g (code (S n)) =
    (step <- core_reduce_recursor (checker (S k) ds []) (S k) ds g (code (S n)) ;;
     match step with Some z => core (S k) ds [] g z | None => Accept (code (S n)) end)) in h.
  rewrite h. destruct (quiet n) as [a b].
  pose proof (@NestedPlan.stop ds [] g (code n) _ IHn a b) as stage.
  pose proof (block_ok (single Direct) nil_ok) as form.
  assert (r : whnf_method (checker (S k) ds []) g (code n) = timed n k (code n)).
  { pose proof (NestedPlan.public form (block_entries Direct) stage (readable n) (S k)) as out.
    unfold whnf in out. rewrite (read_supported (readable n)) in out.
    unfold need in out. cbn [last here later] in out. rewrite Nat.max_0_r in out. exact out. }
  unfold timed in *. cbn [Nat.leb]. destruct (n <=? k).
  - pose proof (@no_rule ds [] g (block_entries Direct) eq_refl LZero motive branch bottom (code n) []
      _ (S k) _ 1 _ r (readable n) (miss n)) as no.
    change (core_reduce_recursor (checker (S k) ds []) (S k) ds g (code (S n)) = Accept None) in no.
    now rewrite no.
  - pose proof (@short_major ds g (block_entries Direct) LZero motive branch bottom (code n) []
      _ (S k) r) as no.
    change (core_reduce_recursor (checker (S k) ds []) (S k) ds g (code (S n)) = Decline OutOfFuel) in no.
    now rewrite no.
Qed.

Theorem threshold n f : whnf f ds [] g (code n) = timed (S n) f (code n).
Proof.
  destruct (quiet n) as [a b].
  assert (form : chunks ds) by exact (block_ok (single Direct) nil_ok).
  pose proof (@NestedPlan.stop ds [] g (code n) _ (waiting n) a b) as stage.
  rewrite (NestedPlan.public form (block_entries Direct) stage (readable n)).
  unfold need. cbn [last here later]. rewrite Nat.max_0_r. reflexivity.
Qed.

Lemma neutral n vs P : term n <> cons vs P.
Proof. destruct n;discriminate. Qed.

Lemma stable n y : ~ contract (term n) y.
Proof.
  revert y. induction n;intros y run;[inversion run|].
  cbn [term] in run. unfold head in run. inversion run;subst.
  - eapply partial_stuck;eassumption.
  - eapply IHn;eassumption.
  - eapply neutral;symmetry;eassumption.
Qed.

Section Typed.
Context {E:VEnv} (base:Base E false)
  (lookup:venv_constants E nameF = Some (fSig false 1 (VLParam 0))).

Lemma body G : VHasType E 0 (prop::G) (VLam (VApp B (VBVar 0)) Maj)
    (VForallE (VApp B (VBVar 0)) prop).
Proof.
  exact (VHasType_lam (VHasType_app (tb base _) (@VDF_bvar E 0 _ _ _ (VLookupZero prop G)))
    (VHasType_app (tb base _) (strat_bottom_typed _ _ _))).
Qed.

Lemma motive_at G x t : VHasType E 0 G x prop -> VHasType E 0 G t (VApp B x) ->
  VIsDefEq E 0 G (VApp (VApp M x) t) Maj prop.
Proof.
  intros p q. pose proof (VDF_beta (body G) p) as a. cbn in a. rewrite vliftN_zero in a.
  exact (VDF_trans (VDF_appDF a q)
    (VDF_beta (VHasType_app (tb base _) (strat_bottom_typed _ _ _)) q)).
Qed.

Theorem typed n : VHasType E 0 ctx (term n) Maj.
Proof.
  induction n; [exact (@VDF_bvar E 0 _ _ _ (VLookupZero Maj []))|].
  pose proof (@VHasType_const E 0 ctx nameF _ [VLZero] lookup
    (Forall_cons VLZero I (Forall_nil _)) eq_refl) as rec.
  pose proof (VHasType_app rec (VHasType_lam (VHasType_sort E 0 ctx VLZero I) (body ctx))) as first.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero prop ctx)) as p.
  pose proof (VDF_defeqDF (VDF_symm (motive_at p (tc base p)))
    (tc base (strat_bottom_typed _ _ _))) as minor_body.
  pose proof (VHasType_app first (VHasType_lam (VHasType_sort E 0 ctx VLZero I) minor_body)) as ready.
  pose proof (strat_bottom_typed E 0 ctx) as a.
  pose proof (VHasType_app (VHasType_app ready a) IHn) as t.
  cbn in t. rewrite !vliftN_zero in t. exact (VDF_defeqDF (motive_at a IHn) t).
Qed.
End Typed.

Theorem realize :
  attempt 2 Direct true = Accept ds /\
  exists E, rebuild ds = Some E /\ SingletonBridge.sound E /\ VCtxWF E 0 ctx /\
    forall n, read [] 1 (code n) = Some (term n) /\
      VHasType E 0 ctx (term n) Maj /\ VWHNF E 0 pat ctx (term n) /\
      forall f, whnf f ds [] g (code n) = timed (S n) f (code n).
Proof.
  assert (ok : attempt 2 Direct true = Accept ds) by reflexivity.
  split;[exact ok|].
  destruct (@PrefixMatchBridge.admitted (single Direct) 2 [] [] venv_empty
    [recAt Direct true] ds start ok) as (E & cert & _ & _ & rb & _ & good).
  pose proof (block_ok (single Direct) nil_ok) as form.
  pose proof (block_entries Direct) as hit.
  destruct (recorded form cert hit) as [base [lookup _]].
  assert (valid : VCtxWF E 0 ctx)
    by exact (vctx_cons (G:=[]) I (VHasType_app (tb base _) (strat_bottom_typed _ _ _))).
  exists E. split;[exact rb|]. split;[exact good|]. split;[exact valid|].
  intro n. split;[apply readable|]. split;[exact (typed base lookup n)|].
  split;[intros y r;exact (stable (proj1 (shape E 0 ctx _ _) r))|apply threshold].
Qed.

Print Assumptions readable.
Print Assumptions miss.
Print Assumptions quiet.
Print Assumptions waiting.
Print Assumptions threshold.
Print Assumptions neutral.
Print Assumptions stable.
Print Assumptions body.
Print Assumptions motive_at.
Print Assumptions typed.
Print Assumptions realize.
