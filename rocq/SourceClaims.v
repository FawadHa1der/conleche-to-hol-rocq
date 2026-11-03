(** Framed checker claims on the verified closed readings.  The structural
    conclusions travel with every result, so recursive calls can reconstruct
    the context and per-valuation annotation grading.  The executable core's
    mutual soundness theorem must still establish these claims for all runs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel
  BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext IOGrade LiteralSound CoreLiterals.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClaims.
Import BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext.
Section Claims.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Definition Full d e T := Frame d e -> Frame d T /\ LeavesSub T e /\
  forall gamma rho, CtxOkS cv env phi d gamma e -> Sat cv env phi gamma rho ->
    LeavesGr cv env phi d e rho ->
    WellDenoted cv env phi rho (readAt d e) /\
    GradedTy cv env phi rho (readAt d T) /\
    interp cv env phi rho (readAt d e) ∈ˢ interp cv env phi rho (readAt d T).
Definition IO d e T := Frame d e -> Frame d T /\ LeavesSub T e /\
  forall gamma rho, CtxOkS cv env phi d gamma e -> Sat cv env phi gamma rho ->
    LeavesGr cv env phi d e rho -> WellDenoted cv env phi rho (readAt d e) ->
    IOGrade.OpenIORelN cv env phi d e T rho (interp cv env phi rho (readAt d e)).
Definition Red d e e' := Frame d e -> Frame d e' /\ LeavesSub e' e /\
  forall gamma rho, CtxOkS cv env phi d gamma e -> Sat cv env phi gamma rho ->
    LeavesGr cv env phi d e rho -> WellDenoted cv env phi rho (readAt d e) ->
    interp cv env phi rho (readAt d e) <> pt ->
    WellDenoted cv env phi rho (readAt d e') /\
    interp cv env phi rho (readAt d e)=interp cv env phi rho (readAt d e').
Definition DefEq d a b :=
  forall gamma rho, Frame d a -> Frame d b ->
    CtxOkS cv env phi d gamma a -> CtxOkS cv env phi d gamma b ->
    Sat cv env phi gamma rho -> LeavesGr cv env phi d a rho -> LeavesGr cv env phi d b rho ->
    WellDenoted cv env phi rho (readAt d a) -> WellDenoted cv env phi rho (readAt d b) ->
    interp cv env phi rho (readAt d a) <> pt -> interp cv env phi rho (readAt d b) <> pt ->
    interp cv env phi rho (readAt d a)=interp cv env phi rho (readAt d b).
Lemma full_io : forall d e T, Full d e T -> IO d e T.
Proof.
  intros d e T h hf; destruct (h hf) as [ht [hs hsem]].
  split; [exact ht|split; [exact hs|intros gamma rho hc hsat hgr hw]].
  destruct (hsem gamma rho hc hsat hgr) as [_ [[hwT hT] hm]].
  apply IOGrade.open_of_mem; exact (conj hwT (conj hT hm)).
Qed.
Lemma full_fvar : forall d i ty, Full d (EFVar i ty) ty.
Proof.
  intros d i ty hf; destruct (frame_fvar_type d i ty hf) as [ht hsub].
  split; [exact ht|split; [exact hsub|intros gamma rho hc hs hg]].
  destruct (leaf_member cv env phi d gamma (EFVar i ty) i ty rho hc hg hs (or_introl eq_refl)) as [hty hm].
  split; [exact I|split; assumption].
Qed.
Lemma full_sort : forall d u, Full d (ESort u) (ESort (LSucc u)).
Proof.
  intros d u hf; split; [split; [reflexivity|split; [reflexivity|intros l h; contradiction]]|].
  split; [intros l h; contradiction|intros gamma rho hc hs hg].
  destruct (@infer_sound V ST env m phi gamma (ESort u) (ESort (LSucc u))
    (Infer_sort env gamma u) rho hs) as [he [ht [hT hm]]].
  exact (conj he (conj (conj ht hT) hm)).
Qed.
Lemma full_nat : forall d n, CoreLiterals.natLitSupported env = true ->
  Full d (ELit (LitNat n)) (EConst natName []).
Proof.
  intros d n hn hf; split; [split; [reflexivity|split; [reflexivity|intros l h; contradiction]]|].
  split; [intros l h; contradiction|intros gamma rho hc hs hg].
  destruct (@LiteralSound.nat_infer_sound V ST env m phi gamma n hn rho hs) as [he [ht [hT hm]]].
  exact (conj he (conj (conj ht hT) hm)).
Qed.
Lemma full_str : forall d s, CoreLiterals.strLitSupported env = true ->
  Full d (ELit (LitStr s)) (EConst CoreLiterals.stringName []).
Proof.
  intros d s hn hf; split; [split; [reflexivity|split; [reflexivity|intros l h; contradiction]]|].
  split; [intros l h; contradiction|intros gamma rho hc hs hg].
  destruct (@LiteralSound.str_infer_sound V ST env m phi gamma s hn rho hs) as [he [ht [hT hm]]].
  exact (conj he (conj (conj ht hT) hm)).
Qed.
End Claims.
End SourceClaims.
Print Assumptions SourceClaims.full_io.
Print Assumptions SourceClaims.full_fvar.
