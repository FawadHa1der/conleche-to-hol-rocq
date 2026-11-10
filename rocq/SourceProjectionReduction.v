(** Actual source projection reduction from installed constructor-field
    equations. Literal preparation, guards, argument selection and framing
    are connected to the executable body. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics BlockInstall BlockPositivity
  MajorPreparation OpenTyping SourceFrame SourceContext SourceClaims SourceSpines SourceReduction SourceProjection
  CoreReduction CoreLiterals SourceMajorPreparation SourceProjectionTypes SourceProjectionFields SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProjectionReduction.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame SourceContext CoreReduction.
Section Reduction.
Context{V:Type}{ST:SetTheory V}{PP:@ProjectionPoint V ST}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cv:=(em_cval model).
Hypothesis fields:SourceProjectionFields.Holds env cv.
Theorem selected:forall d sn i e entry us,
  Env_findProj env sn i=Some entry->getAppFn e=EConst(pe_ctor entry)us->
  length us=length(pe_levelParams entry)->length(getAppArgs e)=pe_numParams entry+pe_numFields entry->
  i<pe_numFields entry->MajorPreparation.entryFireOk entry us=true->
  SourceClaims.Red env model phi d(EProj sn i e)(nth(pe_numParams entry+i)(getAppArgs e)(EBVar 0)).
Proof.
  intros d sn i e entry us hp hh hu ha hi hfire he;change(Frame d e)in he.
  assert(hidx:pe_numParams entry+i<length(getAppArgs e))by lia.
  assert(hin:In(nth(pe_numParams entry+i)(getAppArgs e)(EBVar 0))(getAppArgs e))by(apply nth_In;exact hidx).
  assert(hframes:Forall(Frame d)(getAppArgs e)).
  { rewrite <-(mkAppN_getApp e)in he;exact(proj2(proj1(SourceSpines.frame _ _ _)he)). }
  split;[exact(proj1(Forall_forall _ _)hframes _ hin)|split].
  - intros leaf hl;change(In leaf(MajorPreparation.fvarLeaves e));rewrite <-(mkAppN_getApp e);apply SourceSpines.leaves;right;eexists;split;[exact hin|exact hl].
  - intros gamma rho hc hs hg hw hn.
    destruct hw as[_ hw];change(WellDenoted cv env phi rho(readAt d e))in hw.
    assert(hread:readAt d e=mkAppN(EConst(pe_ctor entry)us)(map(readAt d)(getAppArgs e))).
    { rewrite <-(mkAppN_getApp e)at 1;rewrite SourceSpines.reading,hh;reflexivity. }
    rewrite hread in hw;destruct(SpineModel.wellDenoted_spine_inv cv env phi _ _ _ hw)as[hhead[hargs hslots]].
    rewrite Forall_map in hargs.
    split;[exact(proj1(Forall_forall _ _)hargs _ hin)|].
    change(field(S i)(interp cv env phi rho(readAt d e))=interp cv env phi rho(readAt d(nth(pe_numParams entry+i)(getAppArgs e)(EBVar 0)))).
    change(field(S i)(interp cv env phi rho(readAt d e))<>pt)in hn.
    rewrite hread,SpineModel.interp_apps,SourceProjectionTypes.head_rho,map_map in hn|-*.
    rewrite SourceProjectionTypes.head_rho,map_map in hslots.
    rewrite(fields sn i entry hp phi us(map(fun a=>interp cv env phi rho(readAt d a))(getAppArgs e))hu
      ltac:(rewrite length_map;exact ha)hi hfire hslots hn).
    rewrite nth_indep with(d':=interp cv env phi rho(readAt d(EBVar 0)))by(rewrite length_map;exact hidx).
    exact(map_nth(fun a=>interp cv env phi rho(readAt d a))(getAppArgs e)(EBVar 0)(pe_numParams entry+i)).
Qed.
Theorem reduction:forall mode r,
  (forall d a b,whnf r env d a=ret b->SourceClaims.Red env model phi d a b)->
  forall d sn i e out,reduceProjCore mode r env d sn i e=ret(Some out)->SourceClaims.Red env model phi d(EProj sn i e)out.
Proof.
  intros mode r normal d sn i e out hr;unfold reduceProjCore in hr;apply bind_ok in hr as[e'[hlit hr]].
  destruct(Env_findProj env sn i)as[entry|]eqn:hp;[|discriminate].
  destruct(getAppFn e')eqn:hh;try discriminate.
  destruct(Name_eqb n(pe_ctor entry)&&(i <? pe_numFields entry)&&
    (length(getAppArgs e')=?pe_numParams entry+pe_numFields entry)&&
    (length l=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry l)eqn:hg;[|discriminate].
  destruct(projCertAt env(verifiedChecks mode)n(getAppArgs e'));[|discriminate];inversion hr;subst out.
  repeat rewrite andb_true_iff in hg;destruct hg as[[[[hn hi]ha]hu]hfire].
  apply Name_eqb_eq in hn;subst n;apply Nat.ltb_lt in hi;apply Nat.eqb_eq in ha,hu.
  eapply SourceReduction.trans.
  - apply SourceProjection.reduction;exact(SourceMajorPreparation.projection_literal env model phi(majorCalls r)d(normal d)e e' hlit).
  - exact(selected d sn i e' entry l hp hh hu ha hi hfire).
Qed.
End Reduction.
End SourceProjectionReduction.
Print Assumptions SourceProjectionReduction.reduction.
