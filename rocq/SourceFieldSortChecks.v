(** Every accepted field-sort branch retains the actual inference and
    ensureSort calls, whether the structure is syntactically Prop or not. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono FlatTeleAcc FieldInvariants SourceClaims SourceFull
  ParameterContextBridge OpenFieldContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldSortChecks.
Import BlockInstallation BlockPositivity OpenTyping.
Theorem fields:forall ops env prop large s np fvs idxArgs n sorts,
  checkStructFieldSortsI ops env prop large s np fvs idxArgs n=ret sorts->
  length sorts=n /\forall j u,nth_error sorts j=Some u->exists fv ty,
    nth_error fvs j=Some fv /\opInfer ops env(np+j)(fvarTypeD fv)=ret ty /\
    opEnsureSort ops env(np+j)ty=ret u.
Proof.
  intros ops env prop large s np fvs idxArgs n;induction n;intros sorts hr;cbn[checkStructFieldSortsI]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]u h;discriminate].
  - apply bind_ok in hr as[fv[hfv hr]];apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[u[hu hr]];
      apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[us[hus hr]];inversion hr;subst sorts.
    apply unwrap_ok in hfv;destruct(IHn us hus)as[hlen hi];split;[rewrite length_app;cbn[length];lia|].
    intros j v hv;destruct(Nat.lt_ge_cases j n)as[hj|hj].
    + rewrite nth_error_app1 in hv by lia;exact(hi j v hv).
    + assert(j=n).
      { assert(j<length(us++[u]))by(apply nth_error_Some;rewrite hv;discriminate).
        rewrite length_app,hlen in H;cbn[length]in H;lia. }
      subst j;rewrite nth_error_app2 in hv by lia;rewrite hlen,Nat.sub_diag in hv;inversion hv;subst v.
      exists fv,ty;repeat split;assumption.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem opened:forall n e dep fvs tail gamma rho idxArgs s sorts prop large,
  openPisAtFvars n e dep=Some(fvs,tail)->ParameterContextBridge.FramedType cval env phi gamma dep e->
  Sat cval env phi gamma rho->checkStructFieldSortsI ops env prop large s dep fvs idxArgs n=ret sorts->
  forall xs,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))xs->
  forall i,i<n->interp cval env phi(HoleMonotonicity.consList(firstn i xs)rho)
    (nth i(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))(ESort LZero)) ∈ˢ typeU(Level_eval phi(nth i sorts LZero)).
Proof.
  intros n e dep fvs tail gamma rho idxArgs s sorts prop large hopen htyped hsat hrun xs hfit i hi.
  destruct(fields ops env prop large s dep fvs idxArgs n sorts hrun)as[hslen hfields].
  assert(hui:nth_error sorts i=Some(nth i sorts LZero))by(apply nth_error_nth';lia).
  destruct(hfields i _ hui)as[fv[ty[hfv[hinf hsort]]]].
  assert(hdom:nth_error(map fvarTypeD fvs)i=Some(fvarTypeD fv))by(rewrite nth_error_map,hfv;reflexivity).
  pose proof(ConstructorFieldInvariants.readFields_nth _ dep _ _ hdom)as hread.
  destruct(OpenFieldContext.field cval env phi n e dep fvs tail hopen gamma rho htyped hsat xs hfit i fv hfv)
    as[gamma'[hf[hc[hs hg]]]].
  rewrite(nth_error_nth _ _ (ESort LZero)hread).
  exact(proj2(SourceFull.type_in_sort env model phi(dep+i)(fvarTypeD fv)ty(nth i sorts LZero)gamma' _
    (infer _ _ _ hinf)(sort _ _ _ hsort)hf hc hs hg)).
Qed.
End Reading.
End SourceFieldSortChecks.
Print Assumptions SourceFieldSortChecks.opened.
