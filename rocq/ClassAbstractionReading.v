(** The class match's member abstraction reads as the concrete term when
    its actual added holes contain the installed former values. This is
    proved under binders and at the exact prefix-plus-hole depth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck OpenSyntaxFacts OpenTyping FlatPosMono HoleMono CtorReturn BlockParameterValues
  ReplacementReading FormerReplacementReading ParameterReading.
Import ListNotations.
Unset Implicit Arguments.
Module ClassAbstractionReading.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck OpenSyntaxFacts OpenTyping WholeApplicationReading.
Lemma hole_nth:forall tys base t default,t<length tys->
  nth t(targetHoles tys base)default=EFVar(base+t)(nth t tys BlockRecursors.defaultExpr).
Proof.
  intros tys base t default bound;unfold targetHoles.
  rewrite(@nth_indep Expr _ _ default(EFVar(base+0)(nth 0 tys BlockRecursors.defaultExpr)))
    by(rewrite length_map,length_seq;exact bound).
  rewrite(@map_nth nat Expr(fun i=>EFVar(base+i)(nth i tys BlockRecursors.defaultExpr))(seq 0(length tys))0 t).
  rewrite seq_nth by exact bound;reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Variables(names:list Name)(levels:list Level)(tys:list Expr)(base:nat)(hv:list V)(sigma:nat->V).
Hypothesis count:length hv=length tys.
Hypothesis members:forall n t,InductiveBlocks.findNameIdx names n=Some t->
  t<length tys /\interp cval env phi sigma(EConst n levels)=nth t hv pt.
Theorem under_binders:forall e k rho,ShiftFrame k rho(HoleMonotonicity.consList hv sigma)->
  interp cval env phi rho(closeN(base+length tys)k(targetAbs names levels(targetHoles tys base)e))=
    interp cval env phi rho(closeN(base+length tys)k e).
Proof.
  induction e;intros k rho shifted;cbn[targetAbs closeN interp];try reflexivity.
  - destruct(InductiveBlocks.levelListEq l levels)eqn:level_match;[|reflexivity].
    apply FormerReplacementReading.levelListEq_sound in level_match;subst l.
    destruct(InductiveBlocks.findNameIdx names n)as[t|]eqn:found;[|reflexivity].
    destruct(members n t found)as[bound value];rewrite hole_nth by exact bound;cbn[closeN interp].
    rewrite shifted;replace(base+length tys-1-(base+t))with(length hv-1-t)by lia.
    rewrite(BlockParameterValues.consList_nth V hv sigma pt t ltac:(lia)).
    symmetry;exact value.
  - rewrite IHe1,IHe2 by exact shifted;reflexivity.
  - rewrite IHe1 by exact shifted;apply lamV_congr;intros x member;apply IHe2;apply shiftFrame_push;exact shifted.
  - rewrite IHe1 by exact shifted;apply piV_congr;intros x member;apply IHe2;apply shiftFrame_push;exact shifted.
  - rewrite IHe2 by exact shifted;apply IHe3;apply shiftFrame_push;exact shifted.
  - rewrite IHe by exact shifted;reflexivity.
Qed.
Theorem prefix_value:forall e,FlatPositivityMono.Scoped base e->
  interp cval env phi(HoleMonotonicity.consList hv sigma)
    (readAt(base+length tys)(targetAbs names levels(targetHoles tys base)e))=
  interp cval env phi sigma(readAt base e).
Proof.
  intros e[range closed];unfold readAt;rewrite under_binders by apply shiftFrame_zero.
  rewrite <-count,closeN_add by lia;rewrite interp_liftN.
  apply interp_ext;apply ParameterTelescopeReading.shiftE_consList.
Qed.
End Reading.
End ClassAbstractionReading.
Print Assumptions ClassAbstractionReading.prefix_value.
