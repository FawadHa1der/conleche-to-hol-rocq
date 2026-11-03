(** Actual Quot.lift firing after source major preparation, at every universe.
    The preparation premise is discharged for the actual knot separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax Frontend BlockInstall MajorPreparation OpenTyping SourceFrame SourceContext SourceClaims
  SourceConstants SourceReduction SourceSpines SourceIotaCertificates SpineModel QuotIota QuotIotaSound
  QuotIotaExecution SourceQuotReduction SourceQuotPreparedExecution SourceQuotPreparedValue.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotPreparedReduction.
Import BlockInstallation MajorPreparation OpenTyping SourceFrame SourceContext.
Module B := BasisSyntax.
Module Q := Quotients.
Module E := QuotIotaExecution.
Section Reduction.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_quot:Env_find env quotName=Some B.quotRaw.
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_eq:Env_find env eqName=Some eqCI.
Hypothesis find_lift:Env_find env quotLiftName=Some B.quotLiftStored.
Hypothesis find_ind:Env_find env quotIndName=Some B.quotIndStored.
Hypothesis find_sound:Env_find env quotSoundName=Some B.quotSoundRaw.
Hypothesis val_mk:forall psi,em_cval m quotMkName psi=@Q.quotMkV V C M H(psi uParamName).
Hypothesis val_lift:forall psi,em_cval m quotLiftName psi=@Q.quotLiftV V C M H(psi uParamName)(psi vParamName).
Variable(calls:MajorPreparation.Calls)(mode:CheckMode)(d:nat).
Hypothesis infer_calls:forall e T,opInfer(fullOps calls)env d e=ret T ->SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls:forall a b,opDefEq(fullOps calls)env d a b=ret true ->SourceClaims.DefEq env m phi d a b.
Hypothesis preparation:forall a b,prepareMajor mode calls env d quotLiftName[E.liftRule]a=ret b ->
  SourceClaims.Red env m phi d a b.
Let cv:=em_cval m.
Theorem lift : forall u v A R D f h major reduct,
  verifiedChecks mode=true ->
  runIota mode calls env d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=ret(Some reduct) ->
  SourceClaims.Red env m phi d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])reduct.
Proof.
  intros u v A R D f h major reduct hv hrun hf.
  pose proof hrun as hr;rewrite(SourceQuotPreparedExecution.decompose env find_lift)in hr.
  apply bind_ok in hr as[prepared[hp hr]].
  destruct(SourceQuotPreparedExecution.prepared_shape env find_mk mode(fullOps calls)d u v A R D f h
    major prepared reduct hr)as[us[A'[R'[a[he[hfire hout]]]]]];subst prepared reduct.
  set(prepared:=mkAppN(EConst quotMkName us)[A';R';a])in *.
  pose proof(preparation major prepared hp)as red.
  set(prefix:=mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h])in *.
  assert(hfapp:Frame d(EApp prefix major))by exact hf.
  apply SourceReduction.frame_app in hfapp as[hfp hfm].
  destruct(red hfm)as[hfprepared[hsub hsem]].
  assert(hfnew:Frame d(EApp prefix prepared)).
  { apply SourceReduction.frame_app;auto. }
  assert(hsubnew:LeavesSub(EApp prefix prepared)(EApp prefix major)).
  { intros l hl;apply in_app_iff in hl;apply in_app_iff;destruct hl;auto. }
  assert(hctor:isCtorApp env prepared=true).
  { unfold isCtorApp,prepared;cbn[getAppFn mkAppN];rewrite find_mk;reflexivity. }
  assert(hdirect:runIota mode calls env d(EApp prefix prepared)=
    ret(Some(mkAppN(SourceQuotReduction.rhs u v)[A;R;D;f;h;a]))).
  { change(EApp prefix prepared)with(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;prepared]).
    rewrite(SourceQuotPreparedExecution.decompose env find_lift),prepareMajor_ctor by exact hctor.
    cbn[bind ret];rewrite <-SourceQuotPreparedExecution.prepared_major_irrelevant with(major:=major);exact hr. }
  change(Frame d(mkAppN(SourceQuotReduction.rhs u v)[A;R;D;f;h;a]) /\
    LeavesSub(mkAppN(SourceQuotReduction.rhs u v)[A;R;D;f;h;a])(EApp prefix major) /\
    forall gamma rho,CtxOkS cv env phi d gamma(EApp prefix major) ->Sat cv env phi gamma rho ->
      LeavesGr cv env phi d(EApp prefix major)rho ->WellDenoted cv env phi rho(readAt d(EApp prefix major)) ->
      interp cv env phi rho(readAt d(EApp prefix major))<>pt ->
      WellDenoted cv env phi rho(readAt d(mkAppN(SourceQuotReduction.rhs u v)[A;R;D;f;h;a])) /\
      interp cv env phi rho(readAt d(EApp prefix major))=
      interp cv env phi rho(readAt d(mkAppN(SourceQuotReduction.rhs u v)[A;R;D;f;h;a]))).
  split.
  - apply SourceSpines.frame;split.
    + apply SourceConstants.closed_frame;exact(proj1(SourceQuotReduction.rhs_closed u v))||exact(proj2(SourceQuotReduction.rhs_closed u v)).
    + apply SourceSpines.frame in hfp as[_ hprefix].
      apply SourceSpines.frame in hfprepared as[_ hfields].
      apply SourceQuotReduction.selected with(A':=A')(R':=R');assumption.
  - split.
    + intros l hl;apply SourceSpines.leaves in hl;destruct hl as[hh|[x[hx hl]]].
      * rewrite(SourceConstants.closed_leaves _ (proj1(SourceQuotReduction.rhs_closed u v)))in hh;contradiction.
      * change(In x([A;R;D;f;h]++[a]))in hx;apply in_app_iff in hx;apply in_app_iff.
        destruct hx as[hx|[hx|[]]].
        -- left;exact(SourceSpines.arg_sub [A;R;D;f;h](EConst quotLiftName[u;v])x hx l hl).
        -- subst x;right;apply hsub;exact(SourceSpines.arg_sub [A';R';a](EConst quotMkName us)a
             (or_intror(or_intror(or_introl eq_refl)))l hl).
    + intros gamma rho hc hs hg hw hn.
      assert(hgood:SourceIotaCertificates.Good env m phi d gamma rho(EApp prefix major))by exact(conj hf(conj hc hg)).
      apply SourceIotaCertificates.good_app in hgood as[hgp hgm].
      assert(hgprepared:SourceIotaCertificates.Good env m phi d gamma rho prepared).
      { split;[exact hfprepared|split].
        - exact(ctx_sub cv env phi d gamma major prepared hsub(proj1(proj2 hgm))).
        - exact(leaves_gr_sub cv env phi d major prepared rho hsub(proj2(proj2 hgm))). }
      assert(hwsp:WellDenoted cv env phi rho
        (mkAppN(EConst quotLiftName[u;v])(map(readAt d)[A;R;D;f;h;major]))).
      { change(EConst quotLiftName[u;v])with(readAt d(EConst quotLiftName[u;v])).
        rewrite <-SourceSpines.reading;exact hw. }
      destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi
        (map(readAt d)[A;R;D;f;h;major])(EConst quotLiftName[u;v])rho hwsp)as[_[hwargs hslots]].
      assert(hnsp:SpineModel.apps(@Q.quotLiftV V C M H(Level_eval phi u)(Level_eval phi v))
        (map(interp cv env phi rho)(map(readAt d)[A;R;D;f;h;major]))<>pt).
      { pose proof(@QuotIotaSound.lift_head V C M H env m find_lift val_lift phi rho u v)as hh;fold cv in hh.
        rewrite <-hh,<-SpineModel.interp_apps.
        change(EConst quotLiftName[u;v])with(readAt d(EConst quotLiftName[u;v])).
        rewrite <-SourceSpines.reading;exact hn. }
      pose proof(@QuotIotaSound.lift_head V C M H env m find_lift val_lift phi rho u v)as hhead;fold cv in hhead.
      change(interp cv env phi rho(EConst quotLiftName[u;v])=
        @Q.quotLiftV V C M H(Level_eval phi u)(Level_eval phi v))in hhead.
      rewrite hhead in hslots.
      cbn[map]in hslots,hnsp.
      destruct(@QuotIotaSound.lift_spine_domains V C M H(Level_eval phi u)(Level_eval phi v)
        _ _ _ _ _ _ hslots hnsp)as[_[_[_[_[_ hq]]]]].
      assert(hwm:WellDenoted cv env phi rho(readAt d major)).
      { exact(proj1(proj2 hw)). }
      destruct(@SourceQuotPreparedValue.agreement V C M H env m phi find_quot find_mk val_mk
        (fullOps calls)d gamma rho infer_calls defeq_calls mode u v us A R D f h major A' R' a
        hv hs hgm hgprepared hwm hq red hfire)as[hwp heq];fold cv in heq,hwp.
      change(interp cv env phi rho(readAt d major)=interp cv env phi rho(readAt d prepared))in heq.
      change(WellDenoted cv env phi rho(readAt d prepared))in hwp.
      assert(hwnew:WellDenoted cv env phi rho(readAt d(EApp prefix prepared))).
      { change(WellDenoted cv env phi rho(EApp(readAt d prefix)(readAt d prepared))).
        destruct hw as[hwf[_[p0[A0[B0[hh[ha[hb ht]]]]]]]].
        split;[exact hwf|split;[exact hwp|exists p0,A0,B0;rewrite <-heq;auto]]. }
      assert(heapp:interp cv env phi rho(readAt d(EApp prefix major))=
        interp cv env phi rho(readAt d(EApp prefix prepared))).
      { change(app(interp cv env phi rho(readAt d prefix))(interp cv env phi rho(readAt d major))=
          app(interp cv env phi rho(readAt d prefix))(interp cv env phi rho(readAt d prepared))).
        rewrite heq;reflexivity. }
      unfold prepared in hwp;rewrite SourceSpines.reading in hwp.
      destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi(map(readAt d)[A';R';a])
        (EConst quotMkName us)rho hwp)as[hwhead _].
      destruct hwhead as[ci[hfind hlen]];rewrite find_mk in hfind;inversion hfind;subst ci.
      change(length us=1)in hlen;destruct us as[|u' us];[discriminate|];destruct us;[|discriminate].
      pose proof(@SourceQuotReduction.lift V C M H env m phi find_quot find_mk find_eq find_lift find_ind
        find_sound val_mk val_lift calls d infer_calls defeq_calls mode u v u' A R D f h A' R' a
        (mkAppN(SourceQuotReduction.rhs u v)[A;R;D;f;h;a])hv hdirect)as hfinal.
      destruct(hfinal hfnew)as[_[_ hfinalsem]].
      assert(hnnew:interp cv env phi rho(readAt d(EApp prefix prepared))<>pt).
      { intro he;apply hn;exact(eq_trans heapp he). }
      destruct(hfinalsem gamma rho(ctx_sub cv env phi d gamma _ _ hsubnew hc)hs
        (leaves_gr_sub cv env phi d _ _ rho hsubnew hg)hwnew hnnew)as[hwout heout].
      split;[exact hwout|fold cv in heout;exact(eq_trans heapp heout)].
Qed.
End Reduction.
End SourceQuotPreparedReduction.
Print Assumptions SourceQuotPreparedReduction.lift.
