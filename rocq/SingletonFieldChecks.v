(** Exact large-Prop field guards: each field's inferred universe is
    propositionally zero, or the field itself occurs among result indices.
    The semantic proposition alternative follows from the actual source
    inference/sort services at that field's original open context. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts BlockInstall
  CtorCheckFacts OpenTyping SourceFrame SourceContext SourceClaims SourceFull.
Import ListNotations.
Unset Implicit Arguments.
Module SingletonFieldChecks.
Import BlockInstallation OpenTyping SourceFrame SourceContext.
Theorem fields:forall ops env s np fvs idxArgs n sorts,
  checkStructFieldSortsI ops env true true s np fvs idxArgs n=ret sorts->
  length sorts=n /\forall j u,nth_error sorts j=Some u->exists fv ty,
    nth_error fvs j=Some fv /\opInfer ops env(np+j)(fvarTypeD fv)=ret ty /\
    opEnsureSort ops env(np+j)ty=ret u /\(InductiveBlocks.levelIsProp u=true \/In fv idxArgs).
Proof.
  intros ops env s np fvs idxArgs n;induction n;intros sorts hr;cbn[checkStructFieldSortsI]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]u h;discriminate].
  - apply bind_ok in hr as[fv[hfv hr]];apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[u[hu hr]];
      apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[us[hus hr]];inversion hr;subst sorts.
    apply unwrap_ok in hfv;apply guard_ok in hg as[hg _];apply orb_true_iff in hg.
    destruct(IHn us hus)as[hlen hi];split;[rewrite length_app;cbn[length];lia|].
    intros j v hv;destruct(Nat.lt_ge_cases j n)as[hj|hj].
    + rewrite nth_error_app1 in hv by lia;exact(hi j v hv).
    + assert(j=n).
      { assert(j<length(us++[u]))by(apply nth_error_Some;rewrite hv;discriminate).
        rewrite length_app,hlen in H;cbn[length]in H;lia. }
      subst j;rewrite nth_error_app2 in hv by lia;rewrite hlen,Nat.sub_diag in hv;inversion hv;subst v.
      exists fv,ty;split;[exact hfv|split;[exact ht|split;[exact hu|]]].
      destruct hg as[hg|hg];[left;exact hg|right].
      apply existsb_exists in hg as[x[hx he]];apply ConstructorCheckFacts.exprEq_sound in he;subst x;exact hx.
Qed.
Lemma prop_level:forall u,InductiveBlocks.levelIsProp u=true->forall phi,Level_eval phi u=0.
Proof.
  intros u h phi;unfold InductiveBlocks.levelIsProp in h;destruct(UniverseCompare.isEquiv u LZero)as[[|]|]eqn:he;try discriminate.
  exact(UniverseCompare.isEquiv_sound u LZero he phi).
Qed.
Section Source.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem field:forall s np fvs idxArgs n sorts,
  checkStructFieldSortsI ops env true true s np fvs idxArgs n=ret sorts->forall j u,nth_error sorts j=Some u->
  exists fv,nth_error fvs j=Some fv /\
    ((forall gamma rho,Frame(np+j)(fvarTypeD fv)->
      CtxOkS(em_cval model)env phi(np+j)gamma(fvarTypeD fv)->Sat(em_cval model)env phi gamma rho->
      LeavesGr(em_cval model)env phi(np+j)(fvarTypeD fv)rho->
      WellDenoted(em_cval model)env phi rho(readAt(np+j)(fvarTypeD fv)) /\
      interp(em_cval model)env phi rho(readAt(np+j)(fvarTypeD fv)) ∈ˢ univ 0) \/In fv idxArgs).
Proof.
  intros s np fvs idxArgs n sorts hr j u hj.
  destruct(proj2(fields ops env s np fvs idxArgs n sorts hr)j u hj)as[fv[ty[hfv[hi[hu hg]]]]].
  exists fv;split;[exact hfv|destruct hg as[hprop|hidx];[left|right;exact hidx]].
  intros gamma rho hf hc hs hgr.
  destruct(SourceFull.type_in_sort env model phi(np+j)(fvarTypeD fv)ty u gamma rho(infer _ _ _ hi)(sort _ _ _ hu)
    hf hc hs hgr)as[hw hm];split;[exact hw|apply mem_typeU_zero;rewrite(prop_level u hprop phi)in hm;exact hm].
Qed.
End Source.
End SingletonFieldChecks.
Print Assumptions SingletonFieldChecks.field.
