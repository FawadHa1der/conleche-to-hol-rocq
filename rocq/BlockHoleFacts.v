(** Exact root member-hole and parameter identities from blockNestCtx. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module BlockHoleFacts.
Import BlockInstallation BlockPositivity OpenSyntaxFacts.
Lemma levelSubstGo_identity:forall ks n,UniverseCompare.substGo ks(map LParam ks)n=LParam n.
Proof.
  induction ks;intro n;simpl;[reflexivity|].
  destruct(Name_eqb a n)eqn:he;[apply Name_eqb_eq in he;subst;reflexivity|apply IHks].
Qed.
Lemma levelSubst_identity:forall l ks,UniverseCompare.subst ks(map LParam ks)l=l.
Proof. induction l;intro ks;simpl;try(rewrite IHl);try(rewrite IHl1,IHl2);try reflexivity;apply levelSubstGo_identity. Qed.
Theorem instantiateLevels_identity:forall e ks,instantiateLevels ks(map LParam ks)e=e.
Proof.
  induction e;intro ks;simpl;try reflexivity;try rewrite IHe;try rewrite IHe1;try rewrite IHe2;try rewrite IHe3;try reflexivity.
  - rewrite levelSubst_identity;reflexivity.
  - f_equal;rewrite <-map_id with(l:=l)at 2;apply map_ext;intro u;apply levelSubst_identity.
Qed.
Lemma optionMapM_nth:forall X Y(f:X->option Y)xs ys,optionMapM f xs=Some ys ->
  length ys=length xs /\ forall j x,nth_error xs j=Some x ->exists y,nth_error ys j=Some y /\ f x=Some y.
Proof.
  intros X Y f xs;induction xs as[|x xs ih];intros ys hr;cbn[optionMapM]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]x hx;discriminate].
  - destruct(f x)as[y|]eqn:hy;try discriminate;cbn[optionBind]in hr;destruct(optionMapM f xs)as[zs|]eqn:hz;try discriminate.
    inversion hr;subst;destruct(ih zs eq_refl)as[hl hi];split;[simpl;lia|intros[|j]x0 hx;simpl in hx|-*].
    + inversion hx;subst;exists y;auto.
    + exact(hi j x0 hx).
Qed.
Theorem nestHoles_vars:forall ctx holes,nestHoles ctx=Some holes ->
  length holes=length(ctxNames ctx) /\ forall m,m<length(ctxNames ctx)->
    exists ty,nth_error holes m=Some(EFVar(ctxNumParams ctx+m)ty).
Proof.
  intros ctx holes hr;unfold nestHoles in hr;destruct(optionMapM_nth _ _ _ _ _ hr)as[hl hi];rewrite length_seq in hl;split;[exact hl|].
  intros m hm;assert(hseq:nth_error(seq 0(length(ctxNames ctx)))m=Some m).
  { rewrite nth_error_seq;assert(hb:(m <? length(ctxNames ctx))=true)by(apply Nat.ltb_lt;exact hm);rewrite hb;reflexivity. }
  destruct(hi m m hseq)as[e[he hf]];destruct(ctxFind ctx(nth m(ctxNames ctx)NAnon))as[ci|];try discriminate;destruct ci;try discriminate.
  match type of hf with context[instPisWith ?ps ?cty]=>destruct(instPisWith ps cty)as[ty|]end;try discriminate;inversion hf;subst;exists ty;exact he.
Qed.
Theorem blockNestCtx_shapes:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes) ->
  ctxNames ctx=InductiveBlocks.memberNames p /\ ctxLps ctx=InductiveBlocks.blockLps p /\
  ctxNumParams ctx=InductiveBlocks.bs_nP p /\ length(ctxParams ctx)=ctxNumParams ctx /\
  nestHoles ctx=Some holes.
Proof.
  intros p cvs find ctx holes hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hcv hr]];apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]].
  inversion hr;subst;apply unwrap_ok in hp,hh;destruct(openPisAtFvars_vars _ _ _ _ _ hp)as[hl hi];simpl;repeat split;assumption||reflexivity.
Qed.
Theorem blockNestCtx_images_closed:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes) ->
  forall e,In e(ctxParams ctx++holes)->bvarBound e=0.
Proof.
  intros p cvs find ctx holes hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hcv hr]];apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]].
  inversion hr;subst;apply unwrap_ok in hp,hh;intros e he;cbn[ctxParams]in he;apply in_app_iff in he as[he|he].
  - apply In_nth_error in he as[i hi];destruct(proj2(openPisAtFvars_vars _ _ _ _ _ hp)i e hi)as[ty ->];reflexivity.
  - apply In_nth_error in he as[i hi];destruct(nestHoles_vars _ _ hh)as[hl hv].
    assert(hbound:i<length holes)by(apply nth_error_Some;rewrite hi;discriminate).
    destruct(hv i ltac:(rewrite <-hl;exact hbound))as[ty ht];rewrite hi in ht;inversion ht;reflexivity.
Qed.
End BlockHoleFacts.
Print Assumptions BlockHoleFacts.blockNestCtx_shapes.
