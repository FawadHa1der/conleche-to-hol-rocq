(** Exact syntactic annotation bindings make source leaf grading follow
    from the semantic context itself. This supplies the bridge from actual
    parameter/member-hole contexts to source inference at arbitrary LFP
    candidate frames; it does not assume the inferred type conclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  FlatPosMono HoleMono MajorPreparation SourceFrame SourceContext SourceClaims SourceFull.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBindingContext.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceContext.
Definition ExactBindings d gamma e:=forall i ty,In(i,ty)(MajorPreparation.fvarLeaves e)->
  nth_error gamma(d-1-i)=Some(readAt i ty).
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem leaves:forall d gamma e,Frame d e->ExactBindings d gamma e->forall rho,
  Sat cval env phi gamma rho->LeavesGr cval env phi d e rho.
Proof.
  intros d gamma e[hw[hb hl]]he rho hs i ty hi.
  destruct(leaf_scoped e d i ty hw hi)as[hid hty].
  destruct(@Sat_get V ST cval env phi gamma(d-1-i)(readAt i ty)rho hs(he i ty hi))as[hwt[ht hm]].
  assert(hr:readAt d ty=liftN(S(d-1-i))0(readAt i ty)).
  { unfold readAt;replace d with(i+S(d-1-i))at 1 by lia;apply closeN_add;
      [exact(wscoped_range ty i hty)|pose proof(hl(i,ty)hi);cbn in H;lia]. }
  unfold GradedTy;rewrite hr,WellDenoted_liftN,interp_liftN;split;assumption.
Qed.
Theorem context:forall d gamma e,length gamma=d->Frame d e->ExactBindings d gamma e->CtxOk cval env phi d gamma e.
Proof.
  intros d gamma e hlen hf he;split.
  - apply ctx_from_lookup;[exact hlen|exact(proj1 hf)|exact(proj2(proj2 hf))|exact he].
  - exact(leaves d gamma e hf he).
Qed.
End Contexts.
Section Checked.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem type_in_universe:forall d e ty u gamma rho,
  opInfer ops env d e=ret ty->opEnsureSort ops env d ty=ret u->
  length gamma=d->Frame d e->ExactBindings d gamma e->Sat(em_cval model)env phi gamma rho->
  WellDenoted(em_cval model)env phi rho(readAt d e) /\
  interp(em_cval model)env phi rho(readAt d e) ∈ˢ typeU(Level_eval phi u).
Proof.
  intros d e ty u gamma rho hi hu hlen hf he hs.
  destruct(context(em_cval model)env phi d gamma e hlen hf he)as[hc hg].
  exact(SourceFull.type_in_sort env model phi d e ty u gamma rho(infer _ _ _ hi)(sort _ _ _ hu)hf hc hs(hg rho hs)).
Qed.
Theorem graded:forall d e ty u gamma(r:HoleMonotonicity.FrameRel),
  opInfer ops env d e=ret ty->opEnsureSort ops env d ty=ret u->
  length gamma=d->Frame d e->ExactBindings d gamma e->
  (forall rho rho',r rho rho'->Sat(em_cval model)env phi gamma rho /\Sat(em_cval model)env phi gamma rho')->
  GradedOn(em_cval model)env phi r d e.
Proof.
  intros d e ty u gamma r hi hu hlen hf he hs rho rho' hr;destruct(hs rho rho' hr)as[h1 h2];split.
  - destruct(type_in_universe d e ty u gamma rho hi hu hlen hf he h1)as[hw ht];split;[exact hw|exact(IsTy_of_mem_typeU ht)].
  - destruct(type_in_universe d e ty u gamma rho' hi hu hlen hf he h2)as[hw ht];split;[exact hw|exact(IsTy_of_mem_typeU ht)].
Qed.
End Checked.
End SourceBindingContext.
Print Assumptions SourceBindingContext.context.
Print Assumptions SourceBindingContext.graded.
