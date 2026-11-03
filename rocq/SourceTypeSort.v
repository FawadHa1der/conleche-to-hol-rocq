(** Positive source type-sort metadata denotes a truth value. The dependent
    function case follows actual binder opening and all of its fibres. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity MajorPreparation
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceReduction
  SourceIotaCertificates SourceTypeSortHead PropRead PropReadOpening LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypeSort.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Fixpoint depth T := match T with EForall _ B=>S(depth B)|_=>0 end.
Lemma depth_open : forall T i A k, depth(instantiate1 T (EFVar i A) k)=depth T.
Proof.
  induction T; intros; cbn [instantiate1 depth]; try reflexivity.
  - destruct(n=?k); [reflexivity|destruct(k <? n); reflexivity].
  - rewrite IHT2; reflexivity.
Qed.
Section Sorts.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some(CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Theorem bounded : forall n T, depth T<n -> forall d gamma rho pw,
  SourceIotaCertificates.Good env m phi d gamma rho T -> Sat cv env phi gamma rho ->
  GradedTy cv env phi rho (readAt d T) -> PropRead.typeSortPW env T=Some pw ->
  UniverseCompare.holds phi pw=true -> interp cv env phi rho (readAt d T) ∈ˢ typeU 0.
Proof.
  induction n as [|n ih]; intros T hn d gamma rho pw hg hs hty hp hholds; [lia|].
  destruct T;
    try (eapply SourceTypeSortHead.head; [exact declaration_scope|exact definition_scope|
      intros; discriminate|intros; discriminate|exact hg|exact hs|exact hty|exact hp|exact hholds]).
  - inversion hp; subst pw; discriminate.
  - rename T1 into A; rename T2 into B.
    destruct hg as [hf [hc hgr]].
    destruct (proj1 (SourceReduction.frame_pi d A B) hf) as [hfA [hwB [hbB hlB]]].
    destruct (proj1 (ctx_pi cv env phi d gamma A B) hc) as [hcA hcB].
    assert (hgA : LeavesGr cv env phi d A rho).
    { intros i ty hi; apply(hgr i ty); apply in_app_iff; auto. }
    assert (hgB : LeavesGr cv env phi d B rho).
    { intros i ty hi; apply(hgr i ty); apply in_app_iff; auto. }
    destruct hty as [hwT _].
    change (WellDenoted cv env phi rho (EForall (readAt d A) (closeN d 1 B))) in hwT.
    destruct hwT as [hwA [hTA [hwB' hTB]]].
    assert (hopen : readAt(S d)(instantiate1 B (EFVar d A) 0)=closeN d 1 B).
    { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwB|exact hbB]. }
    assert (hfib : isPropFibres (interp cv env phi rho (readAt d A))
      (fun x=>interp cv env phi (push x rho) (closeN d 1 B))).
    { intros x hx; rewrite <-hopen.
      apply (ih (instantiate1 B (EFVar d A) 0) ltac:(rewrite depth_open; cbn [depth] in hn; lia)
        (S d) (readAt d A::gamma) (push x rho) pw); [ | | | |exact hholds].
      - split; [apply frame_open; assumption|split].
        + apply ctx_open; assumption.
        + apply leaves_gr_open with (gamma:=gamma); try assumption; split; assumption.
      - apply(proj2(@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto.
      - rewrite hopen; split; [exact(hwB' x hx)|exact(hTB x hx)].
      - exact(PropReadOpening.forall_open env A B d pw hp). }
    change (piV (interp cv env phi rho (readAt d A))
      (fun x=>interp cv env phi (push x rho) (closeN d 1 B)) ∈ˢ typeU 0).
    rewrite(piV_true hfib); apply truthVal_mem_univ_zero.
Qed.
Theorem positive : forall T d gamma rho pw,
  SourceIotaCertificates.Good env m phi d gamma rho T -> Sat cv env phi gamma rho ->
  GradedTy cv env phi rho (readAt d T) -> PropRead.typeSortPW env T=Some pw ->
  UniverseCompare.holds phi pw=true -> interp cv env phi rho (readAt d T) ∈ˢ typeU 0.
Proof. intros; eapply bounded with(n:=S(depth T)); [lia|eassumption|eassumption|eassumption|eassumption|eassumption]. Qed.
End Sorts.
End SourceTypeSort.
Print Assumptions SourceTypeSort.positive.
