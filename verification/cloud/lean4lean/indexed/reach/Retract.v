(** Splitting the constructor. A section exists, even though reconstructing
    an arbitrary element from its field need not return that element. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StrengthClosed.
From Joint Require Singleton.
From Reach Require Import Probe Positive Read Focus.
From Reach Require Header.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma wf : VEnvWF model.
Proof. exact (VEnvDeclsWF_to_VEnvWF Positive.history). Qed.

Lemma iota : VIsDefEq model 1 (Positive.ctx (VLParam 0)) (call 1) Positive.result (fiber 2).
Proof.
  pose proof (VEnvWF_closed wf) as cl.
  pose proof (@VIsDefEq_extra0 model (rule 1 (VLParam 0)) wf (or_introl eq_refl)) as eq.
  pose proof (@tcall model 1 (VLParam 0) known (Nat.lt_0_succ 0) eq_refl) as l.
  pose proof (@tresult model 1 (VLParam 0)) as r.
  pose proof (VHasType_lam (VHasType_sort model 1 [minor;motive (VLParam 0)] VLZero I) l) as a.
  pose proof (VHasType_lam (VHasType_sort model 1 [minor;motive (VLParam 0)] VLZero I) r) as b.
  exact (apply_at_fresh cl (apply_at_fresh cl (apply_at_fresh cl eq
    (VHasType_lam (tminor known) a) (VHasType_lam (tminor known) b)) a b) l r).
Qed.

Definition eliminate u m f x := VApp (VApp (VApp (VConst F [u]) m) f) x.
Definition at_ctor m := VForallE prop (VApp (vlift m) (VApp C (VBVar 0))).

Lemma compute u G m f p :
  vlevel_wf 0 u -> VCtxWF model 0 G ->
  VHasType model 0 G m (motive u) ->
  VHasType model 0 G f (at_ctor m) ->
  VHasType model 0 G p prop ->
  VIsDefEq model 0 G (eliminate u m f (VApp C p)) (VApp f p) (VApp m (VApp C p)).
Proof.
  intros w wg hm hf hp.
  pose proof (VCtxSubstEq_cons_explicit (VCtxSubstEq_nil model 0 G vsubst_id vsubst_id)
    (tm known w []) hm) as a.
  pose proof (VCtxSubstEq_cons_explicit a (tminor known) hf) as b.
  pose proof (VCtxSubstEq_cons_explicit b (VHasType_sort model 0 _ VLZero I) hp) as s.
  assert (lv : Forall (vlevel_wf 0) [u]) by (constructor; [exact w|constructor]).
  pose proof (VIsDefEq_substDF wf wg s (VIsDefEq_instL lv iota)) as eq.
  exact eq.
Qed.

Lemma tag G p : VHasType model 0 G p prop -> VHasType model 0 G (VApp C p) B.
Proof. exact (VHasType_app (tc known G)). Qed.

Lemma under G : VHasType model 0 (prop::G) (VApp C (VBVar 0)) B.
Proof. exact (tag (VDF_bvar (VLookupZero prop G))). Qed.

Theorem control G p : VCtxWF model 0 G -> VHasType model 0 G p prop ->
  VIsDefEq model 0 G (observe (VApp C p)) (VSort u2) (VSort u3).
Proof.
  intros wg hp.
  pose proof (VHasType_lam (tb known G) (VHasType_sort model 0 (B::G) u3 I)) as m.
  assert (f : VHasType model 0 G minor0 (at_ctor motive0)).
  { exact (VHasType_lam (VHasType_sort model 0 G VLZero I)
      (VDF_defeqDF (VDF_symm (beta (under G))) (VHasType_sort model 0 (prop::G) u2 I))). }
  exact (VDF_trans (VDF_defeqDF (beta (tag hp)) (@compute u4 G motive0 minor0 p I wg m f hp))
    (VDF_beta (VHasType_sort model 0 (prop::G) u2 I) hp)).
Qed.

Definition family := VLam B prop.
Definition field := VLam prop (VBVar 0).
Definition extract := eliminate u1 family field.
Definition wrap x := VApp C (extract x).

Lemma family_ok G : VHasType model 0 G family (motive u1).
Proof. exact (VHasType_lam (tb known G) (VHasType_sort model 0 _ VLZero I)). Qed.

Lemma family_at G x : VHasType model 0 G x B ->
  VIsDefEq model 0 G (VApp family x) prop (VSort u1).
Proof. exact (VDF_beta (VHasType_sort model 0 (B::G) VLZero I)). Qed.

Lemma field_ok G : VHasType model 0 G field (at_ctor family).
Proof.
  exact (VHasType_lam (VHasType_sort model 0 G VLZero I)
    (VDF_defeqDF (VDF_symm (family_at (under G))) (VDF_bvar (VLookupZero prop G)))).
Qed.

Lemma extract_type G x : VHasType model 0 G x B -> VHasType model 0 G (extract x) prop.
Proof.
  intro h. pose proof (@VHasType_const model 0 G F (Build_VConstant 1 (recTy (VLParam 0)))
    [u1] eq_refl (Forall_cons u1 I (Forall_nil _)) eq_refl) as r.
  pose proof (VHasType_app (VHasType_app (VHasType_app r (family_ok G)) (field_ok G)) h) as app.
  change (VHasType model 0 G (extract x) (VApp family (vliftN 0 0 x))) in app.
  rewrite vliftN_zero in app. exact (VDF_defeqDF (family_at h) app).
Qed.

Theorem section G p : VCtxWF model 0 G -> VHasType model 0 G p prop ->
  VIsDefEq model 0 G (extract (VApp C p)) p prop.
Proof.
  intros wg hp. replace p with (vliftN 0 0 p) at 2 by apply vliftN_zero. exact (VDF_trans (VDF_defeqDF (family_at (tag hp))
    (@compute u1 G family field p I wg (family_ok G) (field_ok G) hp))
    (VDF_beta (VDF_bvar (VLookupZero prop G)) hp)).
Qed.

Theorem idempotent G x : VCtxWF model 0 G -> VHasType model 0 G x B ->
  VIsDefEq model 0 G (wrap (wrap x)) (wrap x) B.
Proof. intros wg h. exact (VDF_appDF (tc known _) (section wg (extract_type h))). Qed.

From Joint Require Import SparseGraph ConstantGraph.
From Joint Require HiddenGraph.
From Reach Require Separate Switch.

Theorem no_field p : ~VIsDefEqU model 0 [B] (VBVar 0) (VApp Positive.C p).
Proof.
  intro h. pose proof (ConstantGraph.closed_eq HiddenGraph.hierarchy
    Separate.constants Separate.equations h) as same.
  exact (proj2 (same atom) (Switch.marked _)).
Qed.

Theorem eta_absent :
  VHasType model 0 [B] (wrap (VBVar 0)) B /\
  ~VIsDefEqU model 0 [B] (VBVar 0) (wrap (VBVar 0)).
Proof. exact (conj (tag (extract_type variable)) (@no_field (extract (VBVar 0)))). Qed.

Definition get1 x :=
  EApp (EApp (EApp (EConst F [one]) (ELam NameAnon BDefault Singleton.B Singleton.prop))
     (ELam NameAnon BDefault Singleton.prop (EBVar 0))) x.
Definition eta1 := EApp Singleton.C (get1 (EBVar 0)).
Definition abstract t := ELam NameAnon BDefault Singleton.B t.

From Joint Require Import CallReader.
Theorem eta_run :
  read [] 1 eta1 = Some (wrap (VBVar 0)) /\
  whnf 12 base [] Probe.ctx (get1 (EBVar 0)) = Accept (EProj Singleton.owner 0 (EBVar 0)) /\
  check_defeq 12 base [] Probe.ctx (EBVar 0) eta1 = Accept tt /\
  check_defeq 12 base [] empty_context (abstract (EBVar 0)) (abstract eta1) = Accept tt.
Proof. repeat split; reflexivity. Qed.

Theorem closed_eta_absent :
  ~VIsDefEqU model 0 [] (VLam B (VBVar 0)) (VLam B (wrap (VBVar 0))).
Proof.
  intro h. pose proof (ConstantGraph.closed_eq HiddenGraph.hierarchy
    Separate.constants Separate.equations h) as same.
  destruct (proj2 (same (arr [] atom)) (conj (fun t h => False_rect _ h)
    (Switch.marked _))) as [_ [_ [w [no _]]]]. contradiction.
Qed.

Lemma fixed G x : VCtxWF model 0 G -> VHasType model 0 G x B ->
  (VIsDefEq model 0 G x (wrap x) B <->
   exists p, VHasType model 0 G p prop /\ VIsDefEq model 0 G x (VApp Positive.C p) B).
Proof.
  intros wg hx. split.
  - intro eq. exists (extract x). exact (conj (extract_type hx) eq).
  - intros (p&hp&eq).
    pose proof (@VHasType_const model 0 G F (Build_VConstant 1 (recTy (VLParam 0)))
      [u1] eq_refl (Forall_cons u1 I (Forall_nil _)) eq_refl) as r.
    pose proof (VDF_appDF (VHasType_app (VHasType_app r (family_ok G)) (field_ok G)) eq) as e.
    change (VIsDefEq model 0 G (extract x) (extract (VApp Positive.C p))
      (VApp family (vliftN 0 0 x))) in e.
    rewrite vliftN_zero in e.
    exact (VDF_trans eq (VDF_symm (VDF_appDF (tc known _)
      (VDF_trans (VDF_defeqDF (family_at hx) e) (section wg hp))))).
Qed.

Theorem observable G x : VCtxWF model 0 G -> VHasType model 0 G x B ->
  VIsDefEq model 0 G x (wrap x) B ->
  VIsDefEq model 0 G (observe x) (VSort u2) (VSort u3).
Proof.
  intros wg hx eq.
  pose proof (@VHasType_const model 0 G F (Build_VConstant 1 (recTy (VLParam 0)))
    [u4] eq_refl (Forall_cons u4 I (Forall_nil _)) eq_refl) as r.
  pose proof (VHasType_lam (tb known G) (VHasType_sort model 0 (B::G) u3 I)) as m.
  assert (f : VHasType model 0 G minor0 (at_ctor motive0)).
  { exact (VHasType_lam (VHasType_sort model 0 G VLZero I)
      (VDF_defeqDF (VDF_symm (Focus.beta (under G))) (VHasType_sort model 0 (prop::G) u2 I))). }
  pose proof (VDF_appDF (VHasType_app (VHasType_app r m) f) eq) as e.
  change (VIsDefEq model 0 G (observe x) (observe (wrap x)) (VApp motive0 (vliftN 0 0 x))) in e.
  rewrite vliftN_zero in e.
  exact (VDF_trans (VDF_defeqDF (Focus.beta hx) e) (control wg (extract_type hx))).
Qed.

Print Assumptions wf.
Print Assumptions iota.
Print Assumptions compute.
Print Assumptions tag.
Print Assumptions under.
Print Assumptions control.
Print Assumptions family_ok.
Print Assumptions family_at.
Print Assumptions field_ok.
Print Assumptions extract_type.
Print Assumptions section.
Print Assumptions idempotent.
Print Assumptions no_field.
Print Assumptions eta_absent.
Print Assumptions eta_run.
Print Assumptions closed_eta_absent.
Print Assumptions fixed.
Print Assumptions observable.
