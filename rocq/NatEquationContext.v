(** The exact two-variable Nat context used by structural certification.
    A successful source comparison yields equality for two members of one
    type, including the proof-point regime. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel
  BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext
  SourceClaims LiteralSound.
Import ListNotations.
Unset Implicit Arguments.
Module NatEquationContext.
Import BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext.
Definition natTy := EConst natName [].
Definition gamma := [natTy;natTy].
Definition NatLeaves e := forall i ty, In (i,ty) (fvarLeaves e) -> i<2 /\ ty=natTy.
Section Context.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Hypothesis nat_decl : LiteralSound.MonoDecl env natName (ESort (LSucc LZero)).
Lemma nat_grade : forall rho, GradedTy (em_cval m) env phi rho natTy.
Proof.
  intro rho; pose proof (@LiteralSound.infer_mono env [] natName (ESort (LSucc LZero)) nat_decl eq_refl) as hi.
  destruct (@infer_sound V ST env m phi [] (EConst natName []) (ESort (LSucc LZero)) hi rho I) as [hw [_ [_ hm]]].
  split; [exact hw|exact (IsTy_of_mem_typeU hm)].
Qed.
Lemma context : forall e, NatLeaves e -> CtxOkS (em_cval m) env phi 2 gamma e.
Proof.
  intros e hl; split; [reflexivity|intros i ty hi].
  destruct (hl i ty hi) as [hbound ->]; split; [exact hbound|split; [reflexivity|]].
  exists natTy; split.
  - assert (i=0 \/ i=1) by lia; destruct H; subst; reflexivity.
  - intros rho hs; reflexivity.
Qed.
Lemma grading : forall e rho, NatLeaves e -> LeavesGr (em_cval m) env phi 2 e rho.
Proof. intros e rho hl i ty hi; destruct (hl i ty hi) as [_ ->]; apply nat_grade. Qed.
Lemma sat : forall rho x y,
  x ∈ˢ interp (em_cval m) env phi rho natTy ->
  y ∈ˢ interp (em_cval m) env phi rho natTy ->
  Sat (em_cval m) env phi gamma (push y (push x rho)).
Proof.
  intros rho x y hx hy; unfold gamma.
  apply Sat_cons; split.
  - apply Sat_cons; split; [exact I|].
    destruct (nat_grade rho) as [hw ht]; exact (conj hw (conj ht hx)).
  - destruct (nat_grade (push x rho)) as [hw ht]; exact (conj hw (conj ht hy)).
Qed.
Lemma sat_members : forall rho, Sat (em_cval m) env phi gamma rho ->
  rho 0 ∈ˢ interp (em_cval m) env phi rho natTy /\
  rho 1 ∈ˢ interp (em_cval m) env phi rho natTy.
Proof.
  intros rho [[_ [_ [_ hx]]] [_ [_ hy]]]; split; [exact hy|exact hx].
Qed.
Lemma members_sat : forall rho,
  rho 0 ∈ˢ interp (em_cval m) env phi rho natTy ->
  rho 1 ∈ˢ interp (em_cval m) env phi rho natTy -> Sat (em_cval m) env phi gamma rho.
Proof.
  intros rho hy hx; cbn [gamma Sat]; split.
  - split; [exact I|destruct (nat_grade (shiftE 1 0 (shiftE 1 0 rho))) as [hw ht]; exact (conj hw (conj ht hx))].
  - destruct (nat_grade (shiftE 1 0 rho)) as [hw ht]; exact (conj hw (conj ht hy)).
Qed.
Theorem equation : forall a b,
  SourceClaims.DefEq env m phi 2 a b -> Frame 2 a -> Frame 2 b ->
  NatLeaves a -> NatLeaves b -> forall rho S,
  Sat (em_cval m) env phi gamma rho -> IsTy S ->
  WellDenoted (em_cval m) env phi rho (readAt 2 a) ->
  WellDenoted (em_cval m) env phi rho (readAt 2 b) ->
  interp (em_cval m) env phi rho (readAt 2 a) ∈ˢ S ->
  interp (em_cval m) env phi rho (readAt 2 b) ∈ˢ S ->
  interp (em_cval m) env phi rho (readAt 2 a)=interp (em_cval m) env phi rho (readAt 2 b).
Proof.
  intros a b hd hfa hfb hla hlb rho S hs hS hwa hwb hma hmb.
  apply (IsTy_eq_of_ne_pt hS hma hmb); intros hna hnb.
  exact (hd gamma rho hfa hfb (context a hla) (context b hlb) hs
    (grading a rho hla) (grading b rho hlb) hwa hwb hna hnb).
Qed.
End Context.
End NatEquationContext.
Print Assumptions NatEquationContext.equation.
