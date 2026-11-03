(** The source checker's leaf/context discipline on the existing closed
    readings.  Structural links to the telescope and grading at a valuation
    are separate, as in Model/Currency.lean. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceContext.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame.
Section Contexts.
Context {V : Type} `{ST : SetTheory V}.
Variable (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Definition GradedTy rho e := WellDenoted cval env phi rho e /\ IsTy (interp cval env phi rho e).
Definition CtxOkS d gamma e := length gamma=d /\
  forall i ty, In (i,ty) (fvarLeaves e) -> i<d /\ WScoped i ty /\
    exists A, nth_error gamma (d-1-i)=Some A /\
      forall rho, Sat cval env phi gamma rho ->
        interp cval env phi rho (readAt d ty) =
          interp cval env phi (shiftE (S (d-1-i)) 0 rho) A.
Definition LeavesGr d e rho := forall i ty, In (i,ty) (fvarLeaves e) ->
  GradedTy rho (readAt d ty).
Definition CtxOk d gamma e := CtxOkS d gamma e /\
  forall rho, Sat cval env phi gamma rho -> LeavesGr d e rho.

Lemma ctx_nil_leaves : forall d gamma e,
  length gamma=d -> fvarLeaves e=[] -> CtxOk d gamma e.
Proof.
  intros d gamma e hl he; split; [split; [exact hl|]|];
    intros; unfold LeavesGr in *; intros; rewrite he in *; contradiction.
Qed.
Lemma ctx_sub : forall d gamma e e', LeavesSub e' e -> CtxOkS d gamma e -> CtxOkS d gamma e'.
Proof. intros d gamma e e' hsub [hl he]; split; [exact hl|intros i ty hi; apply he; apply hsub; exact hi]. Qed.
Lemma leaves_gr_sub : forall d e e' rho, LeavesSub e' e -> LeavesGr d e rho -> LeavesGr d e' rho.
Proof. intros d e e' rho hsub hgr i ty hi; exact (hgr i ty (hsub (i,ty) hi)). Qed.
Lemma ctx_app : forall d gamma f a,
  CtxOkS d gamma (EApp f a) <-> CtxOkS d gamma f /\ CtxOkS d gamma a.
Proof.
  intros; unfold CtxOkS; cbn [fvarLeaves]; split.
  - intros [hl h]; split; split; try exact hl; intros; apply h; apply in_app_iff; auto.
  - intros [[hl hf] [_ ha]]; split; [exact hl|intros i ty h; apply in_app_iff in h; destruct h; auto].
Qed.
Lemma ctx_lam : forall d gamma A b,
  CtxOkS d gamma (ELam A b) <-> CtxOkS d gamma A /\ CtxOkS d gamma b.
Proof. exact ctx_app. Qed.
Lemma ctx_pi : forall d gamma A b,
  CtxOkS d gamma (EForall A b) <-> CtxOkS d gamma A /\ CtxOkS d gamma b.
Proof. exact ctx_app. Qed.
Lemma leaf_member : forall d gamma e i ty rho,
  CtxOkS d gamma e -> LeavesGr d e rho -> Sat cval env phi gamma rho ->
  In (i,ty) (fvarLeaves e) ->
  GradedTy rho (readAt d ty) /\ rho (d-1-i) ∈ˢ interp cval env phi rho (readAt d ty).
Proof.
  intros d gamma e i ty rho [_ hc] hg hs hi.
  destruct (hc i ty hi) as [hib [hw [A [ha he]]]].
  destruct (@Sat_get V ST cval env phi gamma (d-1-i) A rho hs ha) as [_ [_ hm]].
  split; [exact (hg i ty hi)|rewrite (he rho hs); exact hm].
Qed.

Lemma read_next : forall d ty,
  fvarRange ty <= d -> bvarBound ty=0 ->
  readAt (S d) ty = liftN 1 0 (readAt d ty).
Proof.
  intros d ty hf hb; unfold readAt; replace (S d) with (d+1) by lia.
  apply closeN_add; [exact hf|lia].
Qed.
Lemma ctx_from_lookup : forall d gamma e,
  length gamma=d -> WScoped d e -> LeavesBounded e ->
  (forall i ty, In (i,ty) (fvarLeaves e) -> nth_error gamma (d-1-i)=Some (readAt i ty)) ->
  CtxOkS d gamma e.
Proof.
  intros d gamma e hl hw hb hlookup; split; [exact hl|intros i ty hi].
  destruct (leaf_scoped e d i ty hw hi) as [hid hty].
  split; [exact hid|split; [exact hty|]].
  exists (readAt i ty); split; [exact (hlookup i ty hi)|intros rho hs].
  assert (he : readAt d ty=liftN (S (d-1-i)) 0 (readAt i ty)).
  { unfold readAt; replace d with (i + S (d-1-i)) at 1 by lia.
    apply closeN_add; [apply wscoped_range; exact hty|pose proof (hb (i,ty) hi) as hbt; cbn in hbt; lia]. }
  rewrite he,interp_liftN; reflexivity.
Qed.
Lemma ctx_weaken : forall d gamma e A,
  CtxOkS d gamma e -> LeavesBounded e ->
  CtxOkS (S d) (A::gamma) e.
Proof.
  intros d gamma e A [hl hc] hb; split; [cbn; lia|intros i ty hi].
  destruct (hc i ty hi) as [hid [hty [B [hB he]]]].
  assert (hidx : S d-1-i=S (d-1-i)) by lia.
  split; [lia|split; [exact hty|exists B; split]].
  - rewrite hidx; exact hB.
  - intros rho hs; rewrite (read_next d ty),interp_liftN.
    + rewrite (he (shiftE 1 0 rho) (proj1 hs)),hidx.
      apply interp_ext; intro j; unfold shiftE; cbn; f_equal; lia.
    + pose proof (wscoped_range ty i hty); lia.
    + exact (hb (i,ty) hi).
Qed.
Lemma leaves_gr_weaken : forall d gamma e rho x,
  CtxOkS d gamma e -> LeavesBounded e -> LeavesGr d e rho ->
  LeavesGr (S d) e (push x rho).
Proof.
  intros d gamma e rho x [_ hc] hb hg i ty hi.
  destruct (hc i ty hi) as [hid [hty _]].
  rewrite (read_next d ty).
  - unfold GradedTy; rewrite WellDenoted_liftN_zero_push,interp_liftN.
    rewrite (interp_ext cval env phi (readAt d ty) (shiftE_zero_push x rho)); exact (hg i ty hi).
  - pose proof (wscoped_range ty i hty); lia.
  - exact (hb (i,ty) hi).
Qed.
Theorem ctx_open : forall d gamma A body,
  CtxOkS d gamma A -> CtxOkS d gamma body -> Frame d A -> LeavesBounded body ->
  CtxOkS (S d) (readAt d A :: gamma) (instantiate1 body (EFVar d A) 0).
Proof.
  intros d gamma A body hA hb [hwA [hbA hlA]] hlb.
  pose proof (ctx_weaken d gamma A (readAt d A) hA hlA) as hAw.
  pose proof (ctx_weaken d gamma body (readAt d A) hb hlb) as hbw.
  split; [exact (proj1 hAw)|intros i ty hi].
  destruct (instantiate_leaves body (EFVar d A) 0 (i,ty) hi) as [hi'|hi'];
    [exact (proj2 hbw i ty hi')|].
  cbn [fvarLeaves] in hi'; destruct hi' as [he|hi']; [inversion he; subst i ty|exact (proj2 hAw i ty hi')].
  split; [lia|split; [exact hwA|exists (readAt d A); split]].
  - replace (S d-1-d) with 0 by lia; reflexivity.
  - intros rho hs; rewrite (read_next d A).
    + rewrite interp_liftN; replace (S d-1-d) with 0 by lia; reflexivity.
    + apply wscoped_range; exact hwA.
    + exact hbA.
Qed.
Theorem leaves_gr_open : forall d gamma A body rho x,
  CtxOkS d gamma A -> CtxOkS d gamma body -> Frame d A -> LeavesBounded body ->
  LeavesGr d A rho -> LeavesGr d body rho -> GradedTy rho (readAt d A) ->
  LeavesGr (S d) (instantiate1 body (EFVar d A) 0) (push x rho).
Proof.
  intros d gamma A body rho x hA hb [hwA [hbA hlA]] hlb hgA hgb hg i ty hi.
  destruct (instantiate_leaves body (EFVar d A) 0 (i,ty) hi) as [hi'|hi'].
  - exact (leaves_gr_weaken d gamma body rho x hb hlb hgb i ty hi').
  - cbn [fvarLeaves] in hi'; destruct hi' as [he|hi'].
    + inversion he; subst i ty; rewrite (read_next d A).
      * unfold GradedTy; rewrite WellDenoted_liftN_zero_push,interp_liftN.
        rewrite (interp_ext cval env phi (readAt d A) (shiftE_zero_push x rho)); exact hg.
      * apply wscoped_range; exact hwA.
      * exact hbA.
    + exact (leaves_gr_weaken d gamma A rho x hA hlA hgA i ty hi').
Qed.
End Contexts.
End SourceContext.
Print Assumptions SourceContext.ctx_open.
Print Assumptions SourceContext.leaves_gr_open.
