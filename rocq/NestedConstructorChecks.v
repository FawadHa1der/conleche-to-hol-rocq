(** Each full nested datum is tied to its executed source constructor
    check, including common universe names. No normalized-field semantics
    or flat-kind restriction is needed for this lookup. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts
  AcceptedBlockMetadata ConstructorStageConditions NestedRootData NestedDataRows.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorChecks.
Import BlockInstallation BlockPositivity.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)
  (isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)
  (ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level)))(data:list(list NestedRootData.Datum)).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Theorem datum:forall m d,In d(nth m data[])->
  checkConstantVal ops env1(NestedRootData.source d)=ret tt /\
  cv_lparams(NestedRootData.source d)=ctxLps ctx /\NestedRootData.Checked ops env1 ctx holes d.
Proof.
  intros m d inside;destruct(NestedDataRows.datum _ _ _ _ _ _ alignment m d inside)
    as[cs[j[cv[nf[row[selected[source[count checked]]]]]]]].
  pose proof(AcceptedBlockMetadata.constructor_runs ops env0 env1 rawp p isRec cvs ctx holes
    accepted context_run ids index_fields ctors sorts groups_run)as runs.
  pose proof(AcceptedBlockMetadata.constructor_levels ops env0 env1 np decl rawp p isRec cvs ctx holes
    shape_run accepted context_run ctors sorts groups_run)as levels.
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors(fun m=>nth m sorts[])
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)runs levels m cs j cv nf row selected)as[check level].
  cbn[fst]in source;rewrite source;split;[exact check|split;[exact level|exact checked]].
Qed.
End Accepted.
End NestedConstructorChecks.
Print Assumptions NestedConstructorChecks.datum.
