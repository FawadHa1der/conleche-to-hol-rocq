(** One indexed proposition, two constructors, and a finite list of
    dependent recursors. Only names and motive levels vary. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank PureMoreTrace PureMoreSchedule
  LimitDecl LimitHistory LimitTelescope LimitDependent.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition entry := (name * VLevel)%type.
Definition signature (r:entry) := val (fst r) (recTy (snd r)).
Definition spine n :=
  VApp (VApp (VApp (VConst n [a]) (VBVar 2)) (VBVar 1)) (VBVar 0).
Definition branch n i t := VApp (VApp (spine n) i) t.
Definition equation n v i t j := Build_VDefEq 1
  (bind v (branch n i t)) (bind v (VBVar j)) (prod v (fibre 2 i t)).
Definition equations (r:entry) :=
  [equation (fst r) (snd r) (P a) (L a) 1;
   equation (fst r) (snd r) (Q a) (R a) 0].
Definition block rs := Build_VInductDecl 1 0
  [Build_VInductiveType bVal [lVal;rVal]] (map signature rs)
  (flat_map equations rs).
Definition world rs :=
  match venv_add_induct venv_empty (block rs) with
  | Some E => E | None => venv_empty end.

Definition levels (rs:list entry) := map (@snd name VLevel) rs.
Definition valid (rs:list entry) :=
  NoDup (nameB::nameL::nameR::map (@fst name VLevel) rs) /\
  Forall (vlevel_wf 1) (levels rs).

Lemma level_ok rs n v : valid rs -> In (n,v) rs -> vlevel_wf 1 v.
Proof.
  intros [_ w] m. rewrite Forall_forall in w.
  exact (w _ (in_map (@snd name VLevel) _ _ m)).
Qed.

Section Calls.
Context {D:VEnv} {n:name} {v:VLevel} (h:Base D) (w:vlevel_wf 1 v).

Lemma partial_named : venv_constants D n = Some (vcv_const (recVal v)) ->
  VHasType D 1 (ctx v) (spine n) (over (fibre 4 (VBVar 1) (VBVar 0))).
Proof.
  intro k.
  pose proof (@VHasType_const D 1 (ctx v) n _ [a] k
    (vlevel_params_wf 1) eq_refl) as f.
  assert (ok : vlevelWF 1 (recTy v)) by (cbn; repeat constructor; exact w).
  change (VHasType D 1 (ctx v) (VConst n [a]) (vinstL (vlevel_params 1) (recTy v))) in f.
  rewrite (vinstL_params ok) in f.
  assert (m : VHasType D 1 (ctx v) (VBVar 2) (motive v))
    by (apply VDF_bvar; unfold ctx; vlk).
  exact (VHasType_app (VHasType_app (VHasType_app f m) tfirst) tsecond).
Qed.

Lemma rule_pair : venv_constants D n = Some (vcv_const (recVal v)) ->
  forall df, In df (equations (n,v)) -> VDefEqWF D df.
Proof.
  intros k df [<-|[<-|[]]].
  - split; [exact (tbind h w (VHasType_app (VHasType_app (partial_named k) (tp _)) (tl h _)))|].
    split; [exact (tbind h w tfirst)|cbn; repeat split; lia].
  - split; [exact (tbind h w (VHasType_app (VHasType_app (partial_named k) (tq _)) (tr h _)))|].
    split; [exact (tbind h w tsecond)|cbn; repeat split; lia].
Qed.
End Calls.

Lemma base_grows D F : Base D -> venv_ordered D F -> Base F.
Proof.
  intros b o. constructor; apply (venv_ord_const o);
    [exact (knowsB b)|exact (knowsL b)|exact (knowsR b)].
Qed.

Theorem block_wf rs : valid rs -> VInductDeclWF venv_empty (block rs).
Proof.
  intro ok. constructor.
  - intros cv _. reflexivity.
  - change (NoDup (nameB::nameL::nameR::map vcv_name (map signature rs))).
    rewrite map_map. exact (proj1 ok).
  - exact (vid_wf_uvars LimitHistory.declaration_wf).
  - exact (vid_wf_types LimitHistory.declaration_wf).
  - exact (vid_wf_ctors LimitHistory.declaration_wf).
  - intros M N x y cv mem. apply in_map_iff in mem.
    destruct mem as [[n v] [<- m]].
    refine (recursor_wf _ (level_ok ok m)).
    cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
    constructor; reflexivity.
  - intros M N D x y z df mem. apply in_flat_map in mem.
    destruct mem as [[n v] [m r]].
    refine (@rule_pair D n v _ (level_ok ok m) _ df r).
    + refine (base_grows _ (venv_add_const_vals_ordered z)).
      cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
      constructor; reflexivity.
    + exact (venv_add_const_vals_constants z (in_map signature _ _ m)).
Qed.

Lemma installed rs : valid rs ->
  venv_add_induct venv_empty (block rs) = Some (world rs).
Proof.
  intro h. destruct (exists_addInduct (block_wf h)) as [E add].
  unfold world. now rewrite add.
Qed.

Theorem trace rs : valid rs ->
  VEnvDeclsWF [VDInduct (block rs)] (world rs).
Proof.
  intro ok. eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ (block_wf ok) (installed ok))|constructor].
Qed.

Lemma base rs : valid rs -> Base (world rs).
Proof.
  intro ok. constructor.
  - exact (@addInduct_consts _ _ _ bVal (installed ok) (or_introl eq_refl)).
  - exact (@addInduct_consts _ _ _ lVal (installed ok) (or_intror (or_introl eq_refl))).
  - exact (@addInduct_consts _ _ _ rVal (installed ok) (or_intror (or_intror (or_introl eq_refl)))).
Qed.

Lemma known rs n v : valid rs -> In (n,v) rs ->
  venv_constants (world rs) n = Some (vcv_const (recVal v)).
Proof.
  intros ok m. exact (@addInduct_consts _ _ _ (signature (n,v)) (installed ok)
    (or_intror (or_intror (or_intror (in_map signature _ _ m))))).
Qed.

Print Assumptions level_ok.
Print Assumptions partial_named.
Print Assumptions rule_pair.
Print Assumptions base_grows.
Print Assumptions block_wf.
Print Assumptions installed.
Print Assumptions trace.
Print Assumptions base.
Print Assumptions known.
