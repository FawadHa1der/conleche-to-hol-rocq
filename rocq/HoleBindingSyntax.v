(** The temporary member variables created by blockNestCtx have exact
    source annotations and only earlier parameter bindings. This derives
    their frame from closed checked declarations, not from a semantic
    conclusion about constructors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts
  MajorPreparation SourceFrame SourceConstants ParameterContextBridge
  BlockHoleFacts SourceVariableBindings SourceOpenBindings CrestBindingSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module HoleBindingSyntax.
Import BlockInstallation BlockPositivity OpenSyntaxFacts MajorPreparation SourceFrame
  SourceVariableBindings SourceOpenBindings.
Lemma frame_mono:forall d d' e,d<=d'->Frame d e->Frame d' e.
Proof. intros d d' e hd[hw[hb hl]];split;[exact(wscoped_mono e d d' hd hw)|auto]. Qed.
Lemma frame_member:forall vars,Bound vars->forall e,In e vars->Frame(length vars)e.
Proof.
  intros vars hb e he;apply known_frame.
  - intros i ty hh;destruct(hb i(EFVar i ty)hh)as[t[ht[hs hk]]];inversion ht;subst;exact hs.
  - exact(self vars hb e he).
  - apply In_nth_error in he as[i hi];destruct(hb i e hi)as[ty[-> _]];reflexivity.
Qed.
Lemma known_closed:forall e vars,hasFvar e=false->Known vars e.
Proof. intros e vars hc i ty hi;rewrite(SourceConstants.closed_leaves e hc)in hi;contradiction. Qed.
Lemma specialize:forall args e tail vars,
  (forall a,In a args->Frame(length vars)a /\Known vars a)->
  Frame(length vars)e->Known vars e->instPisWith args e=Some tail->
  Frame(length vars)tail /\Known vars tail.
Proof.
  induction args as[|a args ih];intros e tail vars ha hf hk hr.
  - cbn[instPisWith]in hr;inversion hr;subst;auto.
  - destruct e;cbn[instPisWith]in hr;try discriminate.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ hf)as[hA[hw[hb hl]]].
    change(Known vars(EApp e1 e2))in hk;apply known_app in hk as[hkA hkB].
    exact(ih _ tail vars ltac:(intros x hx;apply ha;right;exact hx)
      (frame_instantiate _ _ _ hw hb hl(proj1(ha a(or_introl eq_refl))))
      (known_instantiate _ _ _ _ hkB(proj2(ha a(or_introl eq_refl))))hr).
Qed.
Lemma append_holes:forall holes vars,Bound vars->
  (forall j x,nth_error holes j=Some x->exists ty,
    x=EFVar(length vars+j)ty /\Frame(length vars)ty /\Known vars ty)->Bound(vars++holes).
Proof.
  induction holes as[|h holes ih];intros vars hb hh;[rewrite app_nil_r;exact hb|].
  destruct(hh 0 h eq_refl)as[ty[he[hf hk]]];rewrite Nat.add_0_r in he;subst h.
  assert(hs:Bound(vars++[EFVar(length vars)ty]))by(apply snoc;assumption).
  replace(vars++EFVar(length vars)ty::holes)with((vars++[EFVar(length vars)ty])++holes)by(rewrite <-app_assoc;reflexivity).
  apply ih;[exact hs|].
  intros j x hx;destruct(hh(S j)x hx)as[t[he[ht hkt]]];exists t.
  rewrite length_app;cbn[length];split;[replace(length vars+1+j)with(length vars+S j)by lia;exact he|split].
  - apply(frame_mono(length vars));[lia|exact ht].
  - apply known_append;exact hkt.
Qed.
Theorem holes:forall ctx hs,
  length(ctxParams ctx)=ctxNumParams ctx->Bound(ctxParams ctx)->
  (forall m cv info,m<length(ctxNames ctx)->
    ctxFind ctx(nth m(ctxNames ctx)NAnon)=Some(CIInd cv info)->
    hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0)->
  nestHoles ctx=Some hs->Bound(ctxParams ctx++hs).
Proof.
  intros ctx hs hlen hb hc hr;apply append_holes;[exact hb|].
  unfold nestHoles in hr;destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hr)as[hl hi].
  rewrite length_seq in hl;intros j x hx.
  assert(hj:j<length(ctxNames ctx))by(rewrite <-hl;apply nth_error_Some;rewrite hx;discriminate).
  assert(hseq:nth_error(seq 0(length(ctxNames ctx)))j=Some j).
  { rewrite nth_error_seq;assert(hb':(j <? length(ctxNames ctx))=true)by(apply Nat.ltb_lt;exact hj);rewrite hb';reflexivity. }
  destruct(hi j j hseq)as[y[hy hf]];rewrite hx in hy;inversion hy;subst y.
  destruct(ctxFind ctx(nth j(ctxNames ctx)NAnon))as[ci|]eqn:hfind;try discriminate;destruct ci as[cv|cv value hint|cv|cv info|cv np nf|cv mi rp rules];try discriminate.
  destruct(instPisWith(ctxParams ctx)(cv_type cv))as[ty|]eqn:ht;try discriminate;inversion hf;subst x.
  destruct(hc j cv info hj hfind)as[hfree hbound].
  destruct(specialize(ctxParams ctx)(cv_type cv)ty(ctxParams ctx)
    ltac:(intros a ha;split;[apply frame_member|apply self];assumption)
    (SourceConstants.closed_frame _ _ hfree hbound)(known_closed _ _ hfree)ht)as[hframe hknown].
  exists ty;split;[rewrite hlen;reflexivity|auto].
Qed.
Theorem block:forall p cvs find ctx hs,
  (forall cv,In cv cvs->hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0)->
  (forall n cv info,find n=Some(CIInd cv info)->hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0)->
  blockNestCtx p cvs find=ret(ctx,hs)->Bound(ctxParams ctx++hs).
Proof.
  intros p cvs find ctx hs hc hfind hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hcv hr]];apply unwrap_ok in hcv.
  apply bind_ok in hr as[[ps tail][hp hr]];apply unwrap_ok in hp.
  apply bind_ok in hr as[holes'[hh hr]];apply unwrap_ok in hh;inversion hr;subst ctx hs.
  assert(hin:In cv cvs)by(destruct cvs;cbn[hd_error]in hcv;[discriminate|inversion hcv;left;reflexivity]).
  destruct(hc cv hin)as[hfree hbound].
  destruct(SourceOpenBindings.closed _ _ _ _ hfree hbound hp)as[hps _].
  apply holes;[exact(proj1(openPisAtFvars_vars _ _ _ _ _ hp))|exact hps| |exact hh].
  intros m cv' info hm hf;exact(hfind _ _ _ hf).
Qed.
Theorem crest:forall p cvs find ctx hs cty out,
  (forall cv,In cv cvs->hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0)->
  (forall n cv info,find n=Some(CIInd cv info)->hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0)->
  blockNestCtx p cvs find=ret(ctx,hs)->fvarRange cty=0->bvarBound cty=0->
  nestCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)hs cty=Some out->
  Frame(length(ctxParams ctx++hs))out /\Known(ctxParams ctx++hs)out.
Proof.
  intros p cvs find ctx hs cty out hc hfind hr hf hb hcrest.
  pose proof(block p cvs find ctx hs hc hfind hr)as hv.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hr)as[_[_[_[_ hholes]]]].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes))as hl.
  split.
  - exact(CrestBindingSyntax.frame (ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)hs cty out (eq_sym hl)ltac:(lia)hb hv hcrest).
  - exact(CrestBindingSyntax.known (ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)hs cty out _ (eq_sym hl)ltac:(lia)hb(self _ hv)hcrest).
Qed.
End HoleBindingSyntax.
Print Assumptions HoleBindingSyntax.holes.
