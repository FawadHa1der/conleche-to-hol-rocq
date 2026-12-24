(** The family and constructors retain one parameter. A recursor can
    quantify independently over any finite number of additional levels.
    Its two closed computation rules have the same arity as its signature. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank PureMoreTrace PureMoreSchedule
  LimitDecl LimitHistory LimitTelescope LimitDependent MultiDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition width := name -> nat.
Definition spec n k v := Build_VConstVal (Build_VConstant (S k) (recTy v)) n.
Definition spine n k :=
  VApp (VApp (VApp (VConst n (vlevel_params (S k))) (VBVar 2)) (VBVar 1)) (VBVar 0).
Definition branch n k i t := VApp (VApp (spine n k) i) t.
Definition equation n k v i t j := Build_VDefEq (S k)
  (bind v (branch n k i t)) (bind v (VBVar j)) (prod v (fibre 2 i t)).
Definition pair n k v :=
  [equation n k v (P a) (L a) 1; equation n k v (Q a) (R a) 0].

Definition signature (K:width) (r:entry) := spec (fst r) (K (fst r)) (snd r).
Definition equations (K:width) (r:entry) := pair (fst r) (K (fst r)) (snd r).
Definition block K rs := Build_VInductDecl 1 0
  [Build_VInductiveType bVal [lVal;rVal]] (map (signature K) rs)
  (flat_map (equations K) rs).
Definition world K rs :=
  match venv_add_induct venv_empty (block K rs) with
  | Some E => E | None => venv_empty end.
Definition valid (K:width) (rs:list entry) :=
  NoDup (nameB::nameL::nameR::map (@fst name VLevel) rs) /\
  forall n v, In (n,v) rs -> vlevel_wf (S (K n)) v.

Section Typing.
Context {D:VEnv} {v:VLevel} (k:nat) (h:Base D) (w:vlevel_wf (S k) v).

Lemma tt_index G : VHasType D (S k) G (T a) (VSort (height a)).
Proof. exact (@selector_type D (S k) G a (Nat.lt_0_succ k)). Qed.

Lemma tp G : VHasType D (S k) G (P a) (T a).
Proof.
  refine (VHasType_lam (VHasType_sort D (S k) G a (Nat.lt_0_succ k))
    (VHasType_lam (@VDF_bvar D (S k) _ _ _ (VLookupZero (VSort a) G))
      (VHasType_lam (@VDF_bvar D (S k) _ _ _
        (VLookupSucc (VBVar 0) (VLookupZero (VSort a) G))) _))).
  apply VDF_bvar. vlk.
Qed.

Lemma tq G : VHasType D (S k) G (Q a) (T a).
Proof.
  refine (VHasType_lam (VHasType_sort D (S k) G a (Nat.lt_0_succ k))
    (VHasType_lam (@VDF_bvar D (S k) _ _ _ (VLookupZero (VSort a) G))
      (VHasType_lam (@VDF_bvar D (S k) _ _ _
        (VLookupSucc (VBVar 0) (VLookupZero (VSort a) G))) _))).
  apply VDF_bvar. vlk.
Qed.

Lemma tb G : VHasType D (S k) G (B a) (bTy a).
Proof. exact (@family_type D (knowsB h) (S k) a (Nat.lt_0_succ k) G). Qed.
Lemma tl G : VHasType D (S k) G (L a) (lTy a).
Proof.
  exact (@VHasType_const D (S k) G nameL _ [a] (knowsL h)
    (Forall_cons a (Nat.lt_0_succ k) (Forall_nil _)) eq_refl).
Qed.
Lemma tr G : VHasType D (S k) G (R a) (rTy a).
Proof.
  exact (@VHasType_const D (S k) G nameR _ [a] (knowsR h)
    (Forall_cons a (Nat.lt_0_succ k) (Forall_nil _)) eq_refl).
Qed.

Lemma tdom G : VHasType D (S k) (T a::G) (VApp (B a) (VBVar 0)) (VSort VLZero).
Proof. exact (VHasType_app (tb _) (@VDF_bvar D (S k) _ _ _ (VLookupZero (T a) G))). Qed.

Lemma tm : VHasType D (S k) [] (motive v)
  (VSort (VLIMax (height a) (VLIMax VLZero (VLSucc v)))).
Proof.
  exact (VHasType_forallE (tt_index [])
    (VHasType_forallE (tdom []) (VHasType_sort D (S k) _ v w))).
Qed.

Lemma tleft : VHasType D (S k) [motive v] atL (VSort v).
Proof.
  exact (VHasType_app (VHasType_app
    (@VDF_bvar D (S k) _ _ _ (VLookupZero (motive v) [])) (tp _)) (tl _)).
Qed.

Lemma tright : VHasType D (S k) [atL;motive v] atR (VSort v).
Proof.
  exact (VHasType_app (VHasType_app
    (@VDF_bvar D (S k) _ _ _ (VLookupSucc atL (VLookupZero (motive v) []))) (tq _)) (tr _)).
Qed.

Lemma recursor_wf : VConstantWF D (vcv_const (spec nameF k v)).
Proof.
  split; [|cbn; repeat split; lia]. eexists.
  refine (VHasType_forallE tm (VHasType_forallE tleft (VHasType_forallE tright
    (VHasType_forallE (tt_index _) (VHasType_forallE (tdom _) _))))).
  set (G := dom :: T a :: ctx v).
  assert (m : VHasType D (S k) G (VBVar 4) (motive v)) by (apply VDF_bvar; unfold G,ctx; vlk).
  assert (i : VHasType D (S k) G (VBVar 1) (T a)) by (apply VDF_bvar; unfold G; vlk).
  exact (VHasType_app (VHasType_app m i)
    (@VDF_bvar D (S k) _ _ _ (VLookupZero dom (T a :: ctx v)))).
Qed.

Lemma tbind x A : VHasType D (S k) (ctx v) x A ->
  VHasType D (S k) [] (bind v x) (prod v A).
Proof.
  intro hx. exact (VHasType_lam tm (VHasType_lam tleft (VHasType_lam tright hx))).
Qed.

Lemma tfirst : VHasType D (S k) (ctx v) (VBVar 1) (fibre 2 (P a) (L a)).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.
Lemma tsecond : VHasType D (S k) (ctx v) (VBVar 0) (fibre 2 (Q a) (R a)).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.

Lemma partial n : venv_constants D n = Some (vcv_const (spec n k v)) ->
  VHasType D (S k) (ctx v) (spine n k) (over (fibre 4 (VBVar 1) (VBVar 0))).
Proof.
  intro look.
  pose proof (@VHasType_const D (S k) (ctx v) n _ (vlevel_params (S k)) look
    (vlevel_params_wf _) (vlevel_params_length _)) as f.
  assert (ok : vlevelWF (S k) (recTy v)) by
    (cbn; repeat first [assumption|exact (Nat.lt_0_succ k)|constructor]).
  change (VHasType D (S k) (ctx v) (VConst n (vlevel_params (S k)))
    (vinstL (vlevel_params (S k)) (recTy v))) in f.
  rewrite (vinstL_params ok) in f.
  assert (m : VHasType D (S k) (ctx v) (VBVar 2) (motive v))
    by (apply VDF_bvar; unfold ctx; vlk).
  exact (VHasType_app (VHasType_app (VHasType_app f m) tfirst) tsecond).
Qed.

Lemma rules_wf n : venv_constants D n = Some (vcv_const (spec n k v)) ->
  forall df, In df (pair n k v) -> VDefEqWF D df.
Proof.
  intros look df [<-|[<-|[]]].
  - split; [exact (tbind (VHasType_app (VHasType_app (partial look) (tp _)) (tl _)))|].
    split; [exact (tbind tfirst)|cbn; repeat split; lia].
  - split; [exact (tbind (VHasType_app (VHasType_app (partial look) (tq _)) (tr _)))|].
    split; [exact (tbind tsecond)|cbn; repeat split; lia].
Qed.
End Typing.

Section Block.
Context {K:width} {rs:list entry} (ok:valid K rs).

Theorem block_wf : VInductDeclWF venv_empty (block K rs).
Proof.
  constructor.
  - intros cv _. reflexivity.
  - change (NoDup (nameB::nameL::nameR::map vcv_name (map (signature K) rs))).
    rewrite map_map. exact (proj1 ok).
  - exact (vid_wf_uvars LimitHistory.declaration_wf).
  - exact (vid_wf_types LimitHistory.declaration_wf).
  - exact (vid_wf_ctors LimitHistory.declaration_wf).
  - intros M N x y cv mem. apply in_map_iff in mem.
    destruct mem as [[n v] [<- m]].
    refine (recursor_wf _ (proj2 ok n v m)).
    cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
    constructor; reflexivity.
  - intros M N D x y z df mem. apply in_flat_map in mem.
    destruct mem as [[n v] [m r]].
    refine (@rules_wf D v (K n) _ (proj2 ok n v m) n _ df r).
    + refine (base_grows _ (venv_add_const_vals_ordered z)).
      cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
      constructor; reflexivity.
    + exact (venv_add_const_vals_constants z (in_map (signature K) _ _ m)).
Qed.

Lemma installed :
  venv_add_induct venv_empty (block K rs) = Some (world K rs).
Proof.
  destruct (exists_addInduct block_wf) as [E add].
  unfold world. now rewrite add.
Qed.

Theorem trace :
  VEnvDeclsWF [VDInduct (block K rs)] (world K rs).
Proof.
  eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ block_wf installed)|constructor].
Qed.

Lemma base : Base (world K rs).
Proof.
  constructor.
  - exact (@addInduct_consts _ _ _ bVal installed (or_introl eq_refl)).
  - exact (@addInduct_consts _ _ _ lVal installed (or_intror (or_introl eq_refl))).
  - exact (@addInduct_consts _ _ _ rVal installed (or_intror (or_intror (or_introl eq_refl)))).
Qed.

Lemma known n v : In (n,v) rs ->
  venv_constants (world K rs) n = Some (vcv_const (spec n (K n) v)).
Proof.
  intro m. exact (@addInduct_consts _ _ _ (signature K (n,v)) installed
    (or_intror (or_intror (or_intror (in_map (signature K) _ _ m))))).
Qed.

Lemma installed_pair n v df : In (n,v) rs ->
  In df (pair n (K n) v) -> venv_defeqs (world K rs) df.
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
