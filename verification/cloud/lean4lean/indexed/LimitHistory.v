(** The two successor computations are typed in the signature
    environment, before either computation is installed. The
    universe parameter is shared by all four constants. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank SelectorTheory LimitDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition height v := VLIMax (VLSucc v) (VLIMax v (VLIMax v v)).

Lemma selector_type D U G v : vlevel_wf U v ->
  VHasType D U G (projection_type v) (VSort (height v)).
Proof.
  intro w. pose proof (VHasType_sort D U G v w) as ty.
  pose proof (@VDF_bvar D U _ _ _ (VLookupZero (VSort v) G)) as a.
  pose proof (@VDF_bvar D U _ _ _ (VLookupSucc (VBVar 0)
    (VLookupZero (VSort v) G))) as b.
  pose proof (@VDF_bvar D U _ _ _ (VLookupSucc (VBVar 1)
    (VLookupSucc (VBVar 0) (VLookupZero (VSort v) G)))) as c.
  exact (VHasType_forallE ty (VHasType_forallE a (VHasType_forallE b c))).
Qed.

Lemma family_type D :
  venv_constants D nameB = Some (vcv_const bVal) ->
  forall U v, vlevel_wf U v -> forall G, VHasType D U G (B v) (bTy v).
Proof.
  intros k U v w G. exact (@VHasType_const D U G nameB (vcv_const bVal)
    [v] k (Forall_cons v w (Forall_nil _)) eq_refl).
Qed.

Lemma constructors_wf D : venv_constants D nameB = Some (vcv_const bVal) ->
  VConstantWF D (vcv_const lVal) /\ VConstantWF D (vcv_const rVal).
Proof.
  intro k. pose proof (Nat.lt_0_succ 0) as w.
  pose proof (@family_type D k 1 a w []) as b.
  destruct (@selector_at_wf D 1 a w) as [p [q _]].
  split; split; [exists VLZero| |exists VLZero|].
  - exact (VHasType_app b p).
  - cbn; repeat split; lia.
  - exact (VHasType_app b q).
  - cbn; repeat split; lia.
Qed.

Lemma observer_wf D : venv_constants D nameB = Some (vcv_const bVal) ->
  VConstantWF D (vcv_const fVal).
Proof.
  intro k. pose proof (Nat.lt_0_succ 0) as w.
  pose proof (@family_type D k 1 a w [T a]) as b.
  pose proof (@VDF_bvar D 1 _ _ _ (VLookupZero (T a) [])) as i.
  split; [|cbn; repeat split; lia]. eexists.
  exact (VHasType_forallE (@selector_type D 1 [] a w)
    (VHasType_forallE (VHasType_app b i) (@selector_type D 1 _ (VLSucc a) w))).
Qed.

Lemma computations_wf D :
  venv_constants D nameF = Some (vcv_const fVal) ->
  venv_constants D nameL = Some (vcv_const lVal) ->
  venv_constants D nameR = Some (vcv_const rVal) ->
  VDefEqWF D left /\ VDefEqWF D right.
Proof.
  intros k l r. assert (w : vlevel_wf 1 a) by exact (Nat.lt_0_succ 0).
  pose proof (Forall_cons a w (Forall_nil _)) as ok.
  pose proof (@VHasType_const D 1 [] nameF _ [a] k ok eq_refl) as f.
  pose proof (@VHasType_const D 1 [] nameL _ [a] l ok eq_refl) as x.
  pose proof (@VHasType_const D 1 [] nameR _ [a] r ok eq_refl) as y.
  destruct (@selector_at_wf D 1 a w) as [p [q _]].
  destruct (@selector_at_wf D 1 (VLSucc a) w) as [p' [q' _]].
  split.
  - split; [exact (VHasType_app (VHasType_app f p) x)|].
    split; [exact p'|cbn; repeat split; lia].
  - split; [exact (VHasType_app (VHasType_app f q) y)|].
    split; [exact q'|cbn; repeat split; lia].
Qed.

Theorem declaration_wf : VInductDeclWF venv_empty decl.
Proof.
  constructor.
  - intros cv _. reflexivity.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - intros cv [<-|[<-|[<-|[]]]]; reflexivity.
  - intros cv [<-|[]]. split; [|cbn; repeat split; lia]. eexists.
    exact (VHasType_forallE (@selector_type venv_empty 1 [] a (Nat.lt_0_succ 0))
      (VHasType_sort venv_empty 1 _ VLZero I)).
  - intros M x cv h.
    pose proof (@venv_add_const_vals_constants venv_empty [bVal] M x bVal
      (or_introl eq_refl)) as k.
    destruct (constructors_wf k) as [l r]. destruct h as [<-|[<-|[]]]; assumption.
  - intros M N x y cv [<-|[]]. apply observer_wf.
    exact (venv_ord_const (venv_add_const_vals_ordered y)
      (@venv_add_const_vals_constants venv_empty [bVal] M x bVal (or_introl eq_refl))).
  - intros M N D x y z df h.
    pose proof (venv_add_const_vals_ordered z) as nd.
    pose proof (@venv_add_const_vals_constants N [fVal] D z fVal (or_introl eq_refl)) as f.
    pose proof (@venv_add_const_vals_constants M [lVal;rVal] N y) as ctors.
    destruct (computations_wf f
      (venv_ord_const nd (ctors lVal (or_introl eq_refl)))
      (venv_ord_const nd (ctors rVal (or_intror (or_introl eq_refl))))) as [l r].
    destruct h as [<-|[<-|[]]]; assumption.
Qed.

Theorem history : VEnvDeclsWF [VDInduct decl] E.
Proof.
  eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ declaration_wf added)|constructor].
Qed.

Theorem wf : VEnvWF E.
Proof. exact (VEnvDeclsWF_to_VEnvWF history). Qed.

Lemma tb {U v} (w:vlevel_wf U v) G : VHasType E U G (B v) (bTy v).
Proof. exact (@family_type E eq_refl U v w G). Qed.
Lemma tl {U v} (w:vlevel_wf U v) G : VHasType E U G (L v) (lTy v).
Proof.
  exact (@VHasType_const E U G nameL (vcv_const lVal) [v] eq_refl
    (Forall_cons v w (Forall_nil _)) eq_refl).
Qed.

Lemma tr {U v} (w:vlevel_wf U v) G : VHasType E U G (R v) (rTy v).
Proof.
  exact (@VHasType_const E U G nameR (vcv_const rVal) [v] eq_refl
    (Forall_cons v w (Forall_nil _)) eq_refl).
Qed.

Lemma tf {U v} (w:vlevel_wf U v) G : VHasType E U G (F v) (fTy v).
Proof.
  exact (@VHasType_const E U G nameF (vcv_const fVal) [v] eq_refl
    (Forall_cons v w (Forall_nil _)) eq_refl).
Qed.

Print Assumptions selector_type.
Print Assumptions family_type.
Print Assumptions constructors_wf.
Print Assumptions observer_wf.
Print Assumptions computations_wf.
Print Assumptions declaration_wf.
Print Assumptions history.
Print Assumptions wf.
Print Assumptions tb.
Print Assumptions tl.
Print Assumptions tr.
Print Assumptions tf.
