(** Framed source reduction from a persistent nonpoint rule. Arguments
    may contain source free variables: their verified closed readings feed
    the value contract. Frames and leaf inclusion are proved structurally. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel NonpointRule BlockPositivity
  MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceSpines SourceConstants.
Import ListNotations.
Unset Implicit Arguments.
Module NonpointRuleSource.
Import BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Definition call r us c vs xs ys:=mkAppN(EConst r us)(xs++[mkAppN(EConst c vs)ys]).
Definition reduct rhs rp cp xs ys:=mkAppN rhs(firstn rp xs++skipn cp ys).
Lemma selected_in:forall(A:Type)(xs ys:list A)rp cp x,
  In x(firstn rp xs++skipn cp ys)->In x xs \/ In x ys.
Proof.
  intros A xs ys rp cp x h;apply in_app_iff in h;destruct h as[h|h].
  - left;rewrite <-(firstn_skipn rp xs);apply in_or_app;auto.
  - right;rewrite <-(firstn_skipn cp ys);apply in_or_app;auto.
Qed.
Lemma selected_forall:forall(A:Type)(P:A->Prop)(xs ys:list A)rp cp,
  Forall P xs->Forall P ys->Forall P(firstn rp xs++skipn cp ys).
Proof.
  intros A P xs ys rp cp hx hy;apply Forall_forall;intros x hi.
  destruct(selected_in A xs ys rp cp x hi)as[hin|hin];
    [exact(proj1(Forall_forall _ _)hx x hin)|exact(proj1(Forall_forall _ _)hy x hin)].
Qed.
Lemma read_call:forall d r us c vs xs ys,
  readAt d(call r us c vs xs ys)=call r us c vs(map(readAt d)xs)(map(readAt d)ys).
Proof.
  intros;unfold call;rewrite SourceSpines.reading,map_app;cbn[map];rewrite SourceSpines.reading;reflexivity.
Qed.
Lemma read_reduct:forall d rhs rp cp xs ys,hasFvar rhs=false->
  readAt d(reduct rhs rp cp xs ys)=reduct rhs rp cp(map(readAt d)xs)(map(readAt d)ys).
Proof.
  intros;unfold reduct;rewrite SourceSpines.reading,map_app,<-firstn_map,<-skipn_map.
  unfold readAt at 1;rewrite closeN_of_no_fvar by assumption;reflexivity.
Qed.
Section Source.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(base:nat->V).
Let cv:=em_cval model.
Theorem reduction:forall r us c vs rhs rhsV mi rp cp cf d xs ys,
  hasFvar rhs=false->bvarBound rhs=0->
  NonpointRule.Law cv env phi rhs(interp cv env phi base(EConst r us))
    (interp cv env phi base(EConst c vs))rhsV mi rp cp cf->
  length xs=mi->length ys=cp+cf->
  SourceClaims.Red env model phi d(call r us c vs xs ys)(reduct rhs rp cp xs ys).
Proof.
  intros r us c vs rhs rhsV mi rp cp cf d xs ys hclosed hbound hlaw hx hy hframe.
  apply SourceSpines.frame in hframe as[hhead hargs];apply Forall_app in hargs as[hxs hlast].
  inversion hlast as[|major rest hmajor hnil];subst major rest.
  apply SourceSpines.frame in hmajor as[hchead hys].
  split.
  - apply SourceSpines.frame;split;[apply SourceConstants.closed_frame;assumption|].
    exact(selected_forall Expr(Frame d)xs ys rp cp hxs hys).
  - split.
    + intros l h;apply SourceSpines.leaves in h;destruct h as[h|[e[he hl]]].
      * rewrite(SourceConstants.closed_leaves rhs hclosed)in h;contradiction.
      * apply SourceSpines.leaves;right;destruct(selected_in Expr xs ys rp cp e he)as[hin|hin].
        -- exists e;split;[apply in_or_app;left;exact hin|exact hl].
        -- exists(mkAppN(EConst c vs)ys);split;[apply in_or_app;right;simpl;auto|].
           apply SourceSpines.leaves;right;exists e;auto.
    + intros gamma rho hctx hsat hgr hwd hne.
      rewrite read_call in hwd,hne;unfold call in hwd,hne.
      destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi
        (map(readAt d)xs++[mkAppN(EConst c vs)(map(readAt d)ys)])(EConst r us)rho hwd)
        as[hwhead[hwargs hslots]].
      apply Forall_app in hwargs as[hwxs hwlast];inversion hwlast as[|major rest hwmajor hwnil];subst major rest.
      destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi(map(readAt d)ys)(EConst c vs)rho hwmajor)
        as[hwctor[hwys hctslots]].
      rewrite map_app in hslots;cbn[map]in hslots;rewrite SpineModel.interp_apps in hslots.
      rewrite !SpineModel.interp_apps,map_app in hne;cbn[map]in hne;rewrite SpineModel.interp_apps in hne.
      destruct(NonpointRule.reduct cv env phi rhs(interp cv env phi base(EConst r us))
        (interp cv env phi base(EConst c vs))rhsV mi rp cp cf hlaw rho(map(readAt d)xs)(map(readAt d)ys))
        as[hwout heout];try rewrite length_map;try assumption.
      rewrite read_reduct by exact hclosed;split;[exact hwout|].
      rewrite read_call;unfold call;rewrite SpineModel.interp_apps,map_app;cbn[map];rewrite SpineModel.interp_apps;exact heout.
Qed.
End Source.
End NonpointRuleSource.
Print Assumptions NonpointRuleSource.reduction.
