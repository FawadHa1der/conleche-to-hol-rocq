(** Outside-class constructor metadata comes from the actual class
    checker in the former-stage environment. Later normal-form attachment
    retains those exact entries, regardless of its checking environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  BlockFormerLookups BlockLookupCongruence ClassSeedInputs ClassTableSelection.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOutsideClassMetadata.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Theorem majors:forall keys ops env p ctors params ms,
  classMajors ops env p ctors params keys=ret ms->Forall(ClassSeedInputs.Outside env p)ms.
Proof.
  induction keys;intros ops env p ctors params ms run;cbn[classMajors]in run.
  - inversion run;constructor.
  - apply bind_ok in run as[m[head run]];apply bind_ok in run as[[][pins run]];
      apply bind_ok in run as[rest[tail run]];inversion run;subst ms;constructor.
    + exact(ClassSeedInputs.target _ _ _ _ _ _ _ head).
    + exact(IHkeys _ _ _ _ _ _ tail).
Qed.
Theorem checked:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(ClassSeedInputs.Outside env p)ms.
Proof.
  intros ops env p params ctors rd ms run;unfold checkBlockClasses in run.
  apply bind_ok in run as[reading[readRun run]];apply bind_ok in run as[keys[keyRun run]];
    apply bind_ok in run as[majors'[majorRun run]];apply bind_ok in run as[[][coverage run]].
  inversion run;subst majors';exact(majors _ _ _ _ _ _ _ majorRun).
Qed.
Theorem normalized:forall ops env p params ctors rd ms envC tys table out,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->classesNfs ops envC p tys table ms=ret out->
  forall major,In major out->ClassSeedInputs.Outside env p major.
Proof.
  intros ops env p params ctors rd ms envC tys table out classes normal major inside.
  destruct(ClassTableSelection.origin ops envC p tys table ms out normal major inside)as[original[entries[member ->]]].
  exact(proj1(Forall_forall _ _)(checked _ _ _ _ _ _ _ classes)original member).
Qed.
Theorem pass:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->forall ctx holes,
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  forall envC tys ms,classesNfs ops envC(passShape q)tys(passTable q)(passClasses q)=ret ms->
  forall major,In major ms->majorMember major=None->
  Name_mem(majorInd major)(InductiveBlocks.memberNames(passShape q))=false /\majorInd major<>quotName /\
  length(majorArgs major)=majorNumParams major /\
  nestContainer ctx(majorInd major)=Some(majorNumParams major,majorCtors major).
Proof.
  intros ops env raw rec q run ctx holes context envC tys ms normal major inside outside;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]];apply bind_ok in run as[[css sorts][ctors run]];
    apply bind_ok in run as[[ctx' holes'][context' run]];apply bind_ok in run as[[rd majors][classes run]];
    apply bind_ok in run as[[ks[nfs mid]][positive run]];apply bind_ok in run as[final[seeds run]];
    inversion run;subst q.
  cbn[passShape passFormers passEnv passClasses passTable]in context,normal|-*.
  rewrite context' in context;inversion context;subst ctx' holes'.
  destruct(normalized ops env1 p(ctxParams ctx)css rd majors envC tys(stateCtorNfs final)ms classes normal major inside outside)
    as[absent[nonquot[count container]]].
  split;[exact absent|split;[exact nonquot|split;[exact count|]]].
  pose proof(BlockFormerLookups.context_find p cvs(Env_find env1)ctx holes context')as lookups.
  pose proof(BlockLookupCongruence.container ctx(mkNestCtx[][]0[][]LZero(Env_find env1))
    ltac:(intro n;rewrite lookups;reflexivity)(majorInd major))as same.
  exact(eq_trans same container).
Qed.
End SourceOutsideClassMetadata.
Print Assumptions SourceOutsideClassMetadata.pass.
