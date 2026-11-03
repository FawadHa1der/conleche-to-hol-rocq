(** Complete positive fast-proof classification, following the actual reader
    through lambda, let and application heads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity MajorPreparation
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceReduction
  SourceIotaCertificates SourceCertificates SourceFastHead PropRead PropReadInstantiation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFastPoint.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Proofs.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some(CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Theorem bounded : forall n e, PropReadInstantiation.proofDepth e<n -> forall d gamma rho pw,
  SourceIotaCertificates.Good env m phi d gamma rho e -> Sat cv env phi gamma rho ->
  WellDenoted cv env phi rho (readAt d e) -> PropRead.proofPW env e=Some pw -> PropRead.isProp pw=true ->
  interp cv env phi rho (readAt d e)=pt.
Proof.
  induction n as [|n ih]; intros e hn d gamma rho pw hg hs hw hp hprop; [lia|].
  destruct e;
    try (exact(SourceFastHead.head env m phi declaration_scope definition_scope _ d gamma rho pw hg hs hp hprop)).
  - rename e1 into f; rename e2 into a.
    destruct(proj1(SourceIotaCertificates.good_app env m phi d gamma rho f a) hg) as [hgf _].
    assert(hwf:WellDenoted cv env phi rho(readAt d f))by exact(proj1 hw).
    change (app (interp cv env phi rho (readAt d f)) (interp cv env phi rho (readAt d a))=pt).
    rewrite(ih f ltac:(cbn[PropReadInstantiation.proofDepth]in hn;lia) d gamma rho pw hgf hs hwf hp hprop),app_pt; reflexivity.
  - rename e1 into A; rename e2 into B.
    destruct hg as [hf [hc hgr]].
    destruct(proj1(SourceReduction.frame_lam d A B)hf)as[hfA[hwB[hbB hlB]]].
    destruct(proj1(ctx_lam cv env phi d gamma A B)hc)as[hcA hcB].
    assert(hgA:LeavesGr cv env phi d A rho).
    { intros i ty hi;apply(hgr i ty);apply in_app_iff;auto. }
    assert(hgB:LeavesGr cv env phi d B rho).
    { intros i ty hi;apply(hgr i ty);apply in_app_iff;auto. }
    change(WellDenoted cv env phi rho (ELam(readAt d A)(closeN d 1 B)))in hw.
    destruct hw as[hwA[hTA[hwB' _]]].
    destruct(PropReadInstantiation.proof_inst B env (EFVar d A) 0 pw hp)as[hp' hd].
    assert(hopen:readAt(S d)(instantiate1 B(EFVar d A)0)=closeN d 1 B).
    { unfold readAt;apply closeN_open_binder;[apply wscoped_range;exact hwB|exact hbB]. }
    change(lamV(interp cv env phi rho(readAt d A))(fun x=>interp cv env phi(push x rho)(closeN d 1 B))=pt).
    apply lamV_true;intros x hx;rewrite <-hopen.
    apply(ih (instantiate1 B(EFVar d A)0) ltac:(rewrite hd;cbn[PropReadInstantiation.proofDepth]in hn;lia)
      (S d)(readAt d A::gamma)(push x rho)pw);[| | |exact hp'|exact hprop].
    + split;[apply frame_open;assumption|split].
      * apply ctx_open;assumption.
      * apply leaves_gr_open with(gamma:=gamma);try assumption;split;assumption.
    + apply(proj2(@Sat_cons V ST cv env phi(readAt d A)gamma x rho));auto.
    + rewrite hopen;exact(hwB' x hx).
  - rename e1 into A;rename e2 into v;rename e3 into B.
    destruct hg as[hf[hc hgr]].
    destruct(proj1(SourceReduction.frame_let d A v B)hf)as[hfA[hfv[hwB[hbB hlB]]]].
    destruct(SourceReduction.zeta env m phi d A v B hf)as[hfr[hsub _]].
    destruct(PropReadInstantiation.proof_inst B env v 0 pw hp)as[hp' hd].
    assert(hread:readAt d(instantiate1 B v 0)=inst0(closeN d 1 B)(readAt d v)).
    { unfold readAt,inst0;apply closeN_instantiate1;[apply wscoped_range;exact hwB|exact hbB|exact(proj1(proj2 hfv))]. }
    change(WellDenoted cv env phi rho(readAt d v)/\WellDenoted cv env phi(push(interp cv env phi rho(readAt d v))rho)(closeN d 1 B))in hw.
    destruct hw as[hwv hwb].
    assert(hout:interp cv env phi rho(readAt d(instantiate1 B v 0))=pt).
    { apply(ih (instantiate1 B v 0)ltac:(rewrite hd;cbn[PropReadInstantiation.proofDepth]in hn;lia)d gamma rho pw);
        [|exact hs| |exact hp'|exact hprop].
      - split;[exact hfr|split].
        + exact(ctx_sub cv env phi d gamma _ _ hsub hc).
        + exact(leaves_gr_sub cv env phi d _ _ rho hsub hgr).
      - rewrite hread;apply(proj2(@WellDenoted_inst0 V ST cv env phi(closeN d 1 B)(readAt d v)rho hwv));exact hwb. }
    rewrite hread,interp_inst0 in hout;exact hout.
Qed.
Theorem positive : forall d e, PropRead.isProofFast env e=true -> SourceCertificates.Point env m phi d e.
Proof.
  intros d e hp gamma rho hf hc hs hg hw.
  unfold PropRead.isProofFast in hp;destruct(PropRead.proofPW env e)as[pw|]eqn:hr;[|discriminate].
  exact(bounded(S(PropReadInstantiation.proofDepth e))e ltac:(lia)d gamma rho pw
    (conj hf(conj hc hg))hs hw hr hp).
Qed.
End Proofs.
End SourceFastPoint.
Print Assumptions SourceFastPoint.positive.
