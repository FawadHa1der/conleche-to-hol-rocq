(** A polymorphic payload may evaluate to zero without its source
    isProp flag being true. In that branch, the actual field-universe
    comparisons force every field into Prop at that assignment. Together
    with the source large-Prop branch this covers every zero payload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldInvariants SourceFrame SourceContext SourceClaims SourceFull
  ParameterContextBridge IndexedSingletonFields OpenFieldContext CheckedSingletonDomains.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedZeroDomains.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceContext.
Theorem fields:forall ops env large s np fvs idxArgs n sorts,
  checkStructFieldSortsI ops env false large s np fvs idxArgs n=ret sorts->
  length sorts=n /\forall j u,nth_error sorts j=Some u->exists fv ty,
    nth_error fvs j=Some fv /\opInfer ops env(np+j)(fvarTypeD fv)=ret ty /\
    opEnsureSort ops env(np+j)ty=ret u /\ UniverseCompare.leq u s=Some true.
Proof.
  intros ops env large s np fvs idxArgs n;induction n;intros sorts hr;cbn[checkStructFieldSortsI]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]u h;discriminate].
  - apply bind_ok in hr as[fv[hfv hr]];apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[u[hu hr]];
      apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[us[hus hr]];inversion hr;subst sorts.
    apply unwrap_ok in hfv;cbn[negb]in hg;apply bind_ok in hg as[ok[hle hg]];apply guard_ok in hg as[hg _];subst ok.
    apply unwrap_ok in hle.
    destruct(IHn us hus)as[hlen hi];split;[rewrite length_app;cbn[length];lia|].
    intros j v hv;destruct(Nat.lt_ge_cases j n)as[hj|hj].
    + rewrite nth_error_app1 in hv by lia;exact(hi j v hv).
    + assert(j=n).
      { assert(j<length(us++[u]))by(apply nth_error_Some;rewrite hv;discriminate).
        rewrite length_app,hlen in H;cbn[length]in H;lia. }
      subst j;rewrite nth_error_app2 in hv by lia;rewrite hlen,Nat.sub_diag in hv;inversion hv;subst v.
      exists fv,ty;repeat split;assumption.
Qed.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem zero_fields:forall n e dep fvs tail gamma rho idxArgs s sorts large,
  openPisAtFvars n e dep=Some(fvs,tail)->ParameterContextBridge.FramedType cval env phi gamma dep e->
  Sat cval env phi gamma rho->checkStructFieldSortsI ops env false large s dep fvs idxArgs n=ret sorts->
  Level_eval phi s=0->forall i,i<length(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))->
  forall xs,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))xs->
  interp cval env phi(HoleMonotonicity.consList(firstn i xs)rho)
    (nth i(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))(ESort LZero)) ∈ˢ P.prop C M.
Proof.
  intros n e dep fvs tail gamma rho idxArgs s sorts large hopen htyped hsat hrun hz i hi xs hfit.
  destruct(openPisAtFvars_vars _ _ _ _ _ hopen)as[hlen hvars].
  destruct(fields ops env large s dep fvs idxArgs n sorts hrun)as[hslen hfields].
  assert(hif:i<n)by(rewrite ConstructorFieldInvariants.readFields_length,length_map,hlen in hi;exact hi).
  assert(hui:nth_error sorts i=Some(nth i sorts LZero))by(apply nth_error_nth';lia).
  destruct(hfields i _ hui)as[fv[ty[hfv[hinf[hsort hle]]]]].
  assert(hdom:nth_error(map fvarTypeD fvs)i=Some(fvarTypeD fv))by(rewrite nth_error_map,hfv;reflexivity).
  pose proof(ConstructorFieldInvariants.readFields_nth _ dep _ _ hdom)as hread.
  destruct(OpenFieldContext.field cval env phi n e dep fvs tail hopen gamma rho htyped hsat xs hfit i fv hfv)
    as[gamma'[hf[hc[hs hg]]]].
  destruct(SourceFull.type_in_sort env model phi(dep+i)(fvarTypeD fv)ty(nth i sorts LZero)gamma' _
    (infer _ _ _ hinf)(sort _ _ _ hsort)hf hc hs hg)as[hw hm].
  pose proof(UniverseCompare.leq_sound _ _ hle phi)as hbound;assert(hu:Level_eval phi(nth i sorts LZero)=0)by lia.
  rewrite(nth_error_nth _ _ (ESort LZero)hread);rewrite hu in hm;exact(proj1(@mem_typeU_zero V ST _)hm).
Qed.
Theorem determines:forall n e dep fvs tail gamma rho idxArgs s sorts prop,
  openPisAtFvars n e dep=Some(fvs,tail)->ParameterContextBridge.FramedType cval env phi gamma dep e->
  Sat cval env phi gamma rho->checkStructFieldSortsI ops env prop true s dep fvs idxArgs n=ret sorts->
  Level_eval phi s=0->IndexedSingletonFields.Determines C M H cval env phi rho
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))(map(readAt(dep+n))idxArgs).
Proof.
  intros n e dep fvs tail gamma rho idxArgs s sorts[|]hopen htyped hsat hrun hz.
  - exact(CheckedSingletonDomains.determines C M H env model phi ops infer sort n e dep fvs tail gamma rho idxArgs s sorts hopen htyped hsat hrun).
  - intros i hi;left;exact(zero_fields n e dep fvs tail gamma rho idxArgs s sorts true hopen htyped hsat hrun hz i hi).
Qed.
End Checked.
End CheckedZeroDomains.
Print Assumptions CheckedZeroDomains.determines.
