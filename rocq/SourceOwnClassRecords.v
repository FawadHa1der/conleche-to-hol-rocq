(** Every actual own constructor record survives its returned class's
    executed filter. Its parameters match syntactically; no completeness
    assumption for definitional equality is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  BlockHoleFacts NestedRootContext SourcePassClasses ClassOwnMetadata ClassTableSelection SeedClassMatch SourceNodeReadback
  NestedRootData NestedDataRows NestedPassFacts SourceRecursorWitness SourceReturnedClassRows SourceReturnedClassCoverage SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOwnClassRecords.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Theorem checked:forall ops env raw q ctx holes,
  checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  forall envC tys classes,classesNfs ops envC(passShape q)tys(passTable q)(passClasses q)=ret classes->
  forall major m,In major classes->majorMember major=Some m->
  forall cv nf fields res,In(cv,nf)(nth m(passCtors q)[])->
  In(nestCtorNf ctx[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)cv fields res)(passTable q)->
  In(nestCtorNf ctx[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)cv fields res)(majorNfs major).
Proof.
  intros ops env raw q ctx holes passed context envC tys classes normals major m inside own cv nf fields res ctor recorded.
  destruct(SourcePassClasses.checked _ _ _ _ _ _ passed context)as[parameterRun classRun].
  pose proof(ClassOwnMetadata.classesNfs_own _ _ _ _ _ _ _ _ _
    (ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classRun)normals)as allOwn.
  destruct(proj1(Forall_forall _ _)allOwn major inside m own)
    as[named[levels[args[np[indices[constructors openers]]]]]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[contextLevels[params[count more]]]].
  destruct(NestedRootContext.parameters _ _ _ _ _ context)as[_ variables].
  assert(arguments:majorArgs major=ctxParams ctx).
  { rewrite args,<-params,<-count,firstn_all;reflexivity. }
  assert(readback:map(replaceFVars(nestHoleImg ctx[]))(ctxParams ctx)=ctxParams ctx).
  { rewrite <-(map_id(ctxParams ctx))at 2;apply map_ext_in;intros e member.
    destruct(variables e member)as[i[ty[equal bound]]];rewrite equal;cbn[replaceFVars].
    rewrite SourceNodeReadback.below_parameters by exact bound;reflexivity. }
  apply(ClassTableSelection.checked ops envC(passShape q)tys(passTable q)(passClasses q)classes normals major inside);[exact recorded| |].
  - exists cv,nf;split;[rewrite constructors;exact ctor|reflexivity].
  - cbn[nestCtorNf nfLevels nfArgs];rewrite readback,levels,arguments,openers,contextLevels.
    apply SeedClassMatch.reflexive;apply Forall_forall;intros e member.
    destruct(variables e member)as[i[ty[equal bound]]];rewrite equal;cbn[bvarBound fvarRange].
    split;[reflexivity|rewrite count;lia].
Qed.
Theorem datum:forall ops env raw q ctx holes data,
  checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q->
  NestedPassFacts.Facts ops env raw q ctx holes data->
  forall envC tys classes,classesNfs ops envC(passShape q)tys(passTable q)(passClasses q)=ret classes->
  forall major m d,In major classes->majorMember major=Some m->In d(nth m data[])->
  In(NestedRootData.record ctx d)(majorNfs major).
Proof.
  intros ops env raw q ctx holes data passed facts envC tys classes normals major m d majorIn own inside.
  destruct(NestedDataRows.datum _ _ _ _ _ _(NestedPassFacts.alignment _ _ _ _ _ _ _ facts)m d inside)
    as[cs[j[cv[nf[rowAt[ctorAt[source[count checkedDatum]]]]]]]].
  assert(recorded:In(NestedRootData.record ctx d)(passTable q)).
  { pose proof(NestedPassFacts.recorded _ _ _ _ _ _ _ facts)as records.
    destruct(nth_error data m)as[row|]eqn:selected.
    - rewrite(nth_error_nth _ _ [] selected)in inside.
      exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)records row(nth_error_In _ _ selected))d inside).
    - apply nth_error_None in selected;rewrite nth_overflow in inside by exact selected;contradiction. }
  unfold NestedRootData.record in recorded|-*;rewrite source in recorded|-*;cbn[fst]in recorded|-*.
  apply(checked ops env raw q ctx holes passed(NestedPassFacts.context _ _ _ _ _ _ _ facts)
    envC tys classes normals major m majorIn own cv nf _ _);[|exact recorded].
  rewrite(nth_error_nth _ _ [] rowAt);exact(nth_error_In _ _ ctorAt).
Qed.
Theorem returned:forall ops env raw q ctx holes data,
  checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q->
  NestedPassFacts.Facts ops env raw q ctx holes data->
  forall envC nested block out g pre gens,
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c m d,c<length out->majorMember(SourceTargetClasses.major out c)=Some m->In d(nth m data[])->
  exists target,target<length(genClasses g) /\nth_error(readClasses(passReading q))c=Some target /\
    SourceTargetClasses.major out c=nth target(genClasses g)defaultMajor /\
    In(NestedRootData.record ctx d)(majorNfs(nth target(genClasses g)defaultMajor)).
Proof.
  intros ops env raw q ctx holes data passed facts envC nested block out g pre gens recursors c m d bound own inside.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)recursors c bound)
    as[target[targetBound[reading[major[member targetMember]]]]].
  exists target;split;[exact targetBound|split;[exact reading|split;[exact major|]]].
  rewrite <-major.
  exact(datum ops env raw q ctx holes data passed facts envC _ _
    (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ recursors)
    (SourceTargetClasses.major out c)m d member own inside).
Qed.
End SourceOwnClassRecords.
Print Assumptions SourceOwnClassRecords.checked.
Print Assumptions SourceOwnClassRecords.datum.
Print Assumptions SourceOwnClassRecords.returned.
