(** Both selector and motive levels can use the entire positive-arity
    parameter list of a recursor. B and its constructors stay unary. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank PureMoreTrace PureMoreSchedule
  LimitDecl LimitHistory LimitTelescope LimitDependent MultiDecl FlexDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ranks := name -> VLevel.

Section Telescope.
Variable r : VLevel.

Definition dom := VApp (B r) (VBVar 0).
Definition over t := VForallE (T r) (VForallE dom t).
Definition motive v := over (VSort v).
Definition atL := fibre 0 (P r) (L r).
Definition atR := fibre 1 (Q r) (R r).
Definition ctx v := [atR;atL;motive v].
Definition bind v t := VLam (motive v) (VLam atL (VLam atR t)).
Definition prod v t := VForallE (motive v) (VForallE atL (VForallE atR t)).
Definition recTy v := prod v (over (fibre 4 (VBVar 1) (VBVar 0))).
End Telescope.

Definition spec n k r v := Build_VConstVal (Build_VConstant (S k) (recTy r v)) n.
Definition equation n k r v i t j := Build_VDefEq (S k)
  (bind r v (branch n k i t)) (bind r v (VBVar j)) (prod r v (fibre 2 i t)).
Definition pair n k r v :=
  [equation n k r v (P r) (L r) 1; equation n k r v (Q r) (R r) 0].

Definition signature (J:ranks) (K:width) (r:entry) := spec (fst r) (K (fst r)) (J (fst r)) (snd r).
Definition equations (J:ranks) (K:width) (r:entry) := pair (fst r) (K (fst r)) (J (fst r)) (snd r).
Definition block J K rs := Build_VInductDecl 1 0
  [Build_VInductiveType bVal [lVal;rVal]] (map (signature J K) rs)
  (flat_map (equations J K) rs).
Definition world J K rs :=
  match venv_add_induct venv_empty (block J K rs) with
  | Some E => E | None => venv_empty end.
Definition valid (J:ranks) (K:width) (rs:list entry) :=
  NoDup (nameB::nameL::nameR::map (@fst name VLevel) rs) /\
  forall n v, In (n,v) rs ->
    vlevel_wf (S (K n)) (J n) /\ vlevel_wf (S (K n)) v.

Section Typing.
Context {D:VEnv} {r v:VLevel} (k:nat) (h:Base D) (wr:vlevel_wf (S k) r) (w:vlevel_wf (S k) v).

Lemma tt_index G : VHasType D (S k) G (T r) (VSort (height r)).
Proof. exact (@selector_type D (S k) G r wr). Qed.

Lemma tp G : VHasType D (S k) G (P r) (T r).
Proof.
  refine (VHasType_lam (VHasType_sort D (S k) G r wr)
    (VHasType_lam (@VDF_bvar D (S k) _ _ _ (VLookupZero (VSort r) G))
      (VHasType_lam (@VDF_bvar D (S k) _ _ _
        (VLookupSucc (VBVar 0) (VLookupZero (VSort r) G))) _))).
  apply VDF_bvar. vlk.
Qed.

Lemma tq G : VHasType D (S k) G (Q r) (T r).
Proof.
  refine (VHasType_lam (VHasType_sort D (S k) G r wr)
    (VHasType_lam (@VDF_bvar D (S k) _ _ _ (VLookupZero (VSort r) G))
      (VHasType_lam (@VDF_bvar D (S k) _ _ _
        (VLookupSucc (VBVar 0) (VLookupZero (VSort r) G))) _))).
  apply VDF_bvar. vlk.
Qed.

Lemma tb G : VHasType D (S k) G (B r) (bTy r).
Proof. exact (@family_type D (knowsB h) (S k) r wr G). Qed.
Lemma tl G : VHasType D (S k) G (L r) (lTy r).
Proof.
  exact (@VHasType_const D (S k) G nameL _ [r] (knowsL h)
    (Forall_cons r wr (Forall_nil _)) eq_refl).
Qed.
Lemma tr G : VHasType D (S k) G (R r) (rTy r).
Proof.
  exact (@VHasType_const D (S k) G nameR _ [r] (knowsR h)
    (Forall_cons r wr (Forall_nil _)) eq_refl).
Qed.

Lemma tdom G : VHasType D (S k) (T r::G) (VApp (B r) (VBVar 0)) (VSort VLZero).
Proof. exact (VHasType_app (tb _) (@VDF_bvar D (S k) _ _ _ (VLookupZero (T r) G))). Qed.

Lemma tm : VHasType D (S k) [] (motive r v)
  (VSort (VLIMax (height r) (VLIMax VLZero (VLSucc v)))).
Proof.
  exact (VHasType_forallE (tt_index [])
    (VHasType_forallE (tdom []) (VHasType_sort D (S k) _ v w))).
Qed.

Lemma tleft : VHasType D (S k) [motive r v] (atL r) (VSort v).
Proof.
  exact (VHasType_app (VHasType_app
    (@VDF_bvar D (S k) _ _ _ (VLookupZero (motive r v) [])) (tp _)) (tl _)).
Qed.

Lemma tright : VHasType D (S k) [(atL r);motive r v] (atR r) (VSort v).
Proof.
  exact (VHasType_app (VHasType_app
    (@VDF_bvar D (S k) _ _ _ (VLookupSucc (atL r) (VLookupZero (motive r v) []))) (tq _)) (tr _)).
Qed.

Lemma recursor_wf : VConstantWF D (vcv_const (spec nameF k r v)).
Proof.
  split; [|cbn; repeat split; lia]. eexists.
  refine (VHasType_forallE tm (VHasType_forallE tleft (VHasType_forallE tright
    (VHasType_forallE (tt_index _) (VHasType_forallE (tdom _) _))))).
  set (G := (dom r) :: T r :: ctx r v).
  assert (m : VHasType D (S k) G (VBVar 4) (motive r v)) by (apply VDF_bvar; unfold G,ctx; vlk).
  assert (i : VHasType D (S k) G (VBVar 1) (T r)) by (apply VDF_bvar; unfold G; vlk).
  exact (VHasType_app (VHasType_app m i)
    (@VDF_bvar D (S k) _ _ _ (VLookupZero (dom r) (T r :: ctx r v)))).
Qed.

Lemma tbind x A : VHasType D (S k) (ctx r v) x A ->
  VHasType D (S k) [] (bind r v x) (prod r v A).
Proof.
  intro hx. exact (VHasType_lam tm (VHasType_lam tleft (VHasType_lam tright hx))).
Qed.

Lemma tfirst : VHasType D (S k) (ctx r v) (VBVar 1) (fibre 2 (P r) (L r)).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.
Lemma tsecond : VHasType D (S k) (ctx r v) (VBVar 0) (fibre 2 (Q r) (R r)).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.

Lemma partial n : venv_constants D n = Some (vcv_const (spec n k r v)) ->
  VHasType D (S k) (ctx r v) (spine n k) (over r (fibre 4 (VBVar 1) (VBVar 0))).
Proof.
  intro look.
  pose proof (@VHasType_const D (S k) (ctx r v) n _ (vlevel_params (S k)) look
    (vlevel_params_wf _) (vlevel_params_length _)) as f.
  assert (ok : vlevelWF (S k) (recTy r v)) by
    (cbn; repeat first [assumption|exact wr|constructor]).
  change (VHasType D (S k) (ctx r v) (VConst n (vlevel_params (S k)))
    (vinstL (vlevel_params (S k)) (recTy r v))) in f.
  rewrite (vinstL_params ok) in f.
  assert (m : VHasType D (S k) (ctx r v) (VBVar 2) (motive r v))
    by (apply VDF_bvar; unfold ctx; vlk).
  exact (VHasType_app (VHasType_app (VHasType_app f m) tfirst) tsecond).
Qed.

Lemma rules_wf n : venv_constants D n = Some (vcv_const (spec n k r v)) ->
  forall df, In df (pair n k r v) -> VDefEqWF D df.
Proof.
  intros look df [<-|[<-|[]]].
  - split; [exact (tbind (VHasType_app (VHasType_app (partial look) (tp _)) (tl _)))|].
    split; [exact (tbind tfirst)|cbn; repeat split; lia].
  - split; [exact (tbind (VHasType_app (VHasType_app (partial look) (tq _)) (tr _)))|].
    split; [exact (tbind tsecond)|cbn; repeat split; lia].
Qed.
End Typing.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).

Theorem block_wf : VInductDeclWF venv_empty (block J K rs).
Proof.
  constructor.
  - intros cv _. reflexivity.
  - change (NoDup (nameB::nameL::nameR::map vcv_name (map (signature J K) rs))).
    rewrite map_map. exact (proj1 ok).
  - exact (vid_wf_uvars LimitHistory.declaration_wf).
  - exact (vid_wf_types LimitHistory.declaration_wf).
  - exact (vid_wf_ctors LimitHistory.declaration_wf).
  - intros M N x y cv mem. apply in_map_iff in mem.
    destruct mem as [[n v] [<- m]].
    refine (recursor_wf _ (proj1 (proj2 ok n v m)) (proj2 (proj2 ok n v m))).
    cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
    constructor; reflexivity.
  - intros M N D x y z df mem. apply in_flat_map in mem.
    destruct mem as [[n v] [m r]].
    refine (@rules_wf D (J n) v (K n) _ (proj1 (proj2 ok n v m)) (proj2 (proj2 ok n v m)) n _ df r).
    + refine (base_grows _ (venv_add_const_vals_ordered z)).
      cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
      constructor; reflexivity.
    + exact (venv_add_const_vals_constants z (in_map (signature J K) _ _ m)).
Qed.

Lemma installed :
  venv_add_induct venv_empty (block J K rs) = Some (world J K rs).
Proof.
  destruct (exists_addInduct block_wf) as [E add].
  unfold world. now rewrite add.
Qed.

Theorem trace :
  VEnvDeclsWF [VDInduct (block J K rs)] (world J K rs).
Proof.
  eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ block_wf installed)|constructor].
Qed.

Lemma base : Base (world J K rs).
Proof.
  constructor.
  - exact (@addInduct_consts _ _ _ bVal installed (or_introl eq_refl)).
  - exact (@addInduct_consts _ _ _ lVal installed (or_intror (or_introl eq_refl))).
  - exact (@addInduct_consts _ _ _ rVal installed (or_intror (or_intror (or_introl eq_refl)))).
Qed.

Lemma known n v : In (n,v) rs ->
  venv_constants (world J K rs) n = Some (vcv_const (spec n (K n) (J n) v)).
Proof.
  intro m. exact (@addInduct_consts _ _ _ (signature J K (n,v)) installed
    (or_intror (or_intror (or_intror (in_map (signature J K) _ _ m))))).
Qed.

Lemma installed_pair n v df : In (n,v) rs ->
  In df (pair n (K n) (J n) v) -> venv_defeqs (world J K rs) df.
Proof.
  intros m d. apply (addInduct_iotas installed).
  apply in_flat_map. exists (n,v). now split.
Qed.
End Block.

Print Assumptions tt_index.
Print Assumptions tp.
Print Assumptions tq.
Print Assumptions tb.
Print Assumptions tl.
Print Assumptions tr.
Print Assumptions tdom.
Print Assumptions tm.
Print Assumptions tleft.
Print Assumptions tright.
Print Assumptions recursor_wf.
Print Assumptions tbind.
Print Assumptions tfirst.
Print Assumptions tsecond.
Print Assumptions partial.
Print Assumptions rules_wf.
Print Assumptions block_wf.
Print Assumptions installed.
Print Assumptions trace.
Print Assumptions base.
Print Assumptions known.
Print Assumptions installed_pair.
