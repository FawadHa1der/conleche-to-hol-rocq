(** The complete accepted pass table supplies closure for the generated
    prefix, including nested and seeded records. Every generator premise
    is recovered from its actual execution and the prior static state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  CachedBlockStatic SourcePassTableScope SourcePassContextParameters SourceReturnedClassCoverage SourceRecursorWitness
  SourceScopes InductiveStageScopes GeneratedPrefixClosed ClassInputClosed AcceptedPrefixScope
  ClassMotiveOrder ClassFieldBounds ClassReadBounds BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePassGeneratorClosure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall GeneratedPrefixClosed.
Lemma stages:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->
  checkBlockInds ops env raw rec=ret(passEnv q,(passFormers q,passShape q)) /\
  checkBlockCtors ops(passEnv q)(passEnv q)(passShape q)
    (combine(InductiveBlocks.bs_members(passShape q))(passFormers q))=ret(passCtors q,passSorts q).
Proof.
  intros ops env raw rec q run;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]];apply bind_ok in run as[[css sorts][ctors run]];
    apply bind_ok in run as[[ctx holes][context run]];apply bind_ok in run as[[rd majors][classes run]];
    apply bind_ok in run as[[ks[nfs mid]][positive run]];apply bind_ok in run as[final[seeds run]];
    inversion run;subst q;exact(conj formers ctors).
Qed.
Theorem checked:forall mode fuel env raw rec q ctx holes nested block out g pre gens,
  let ops:=CoreKnot.opsAt mode fuel in
  let envC:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)in
  CachedBlockStatic.Holds env->checkBlockPass ops env raw rec=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  SourceClosed g /\Forall Closed(genFormerTys g).
Proof.
  intros mode fuel env raw rec q ctx holes nested block out g pre gens ops envC static passed context facts.
  destruct(stages _ _ _ _ _ passed)as[formers constructors].
  pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed context)as params.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes;rewrite params in classes.
  pose proof(CachedBlockStatic.scopes _ (SourcePassTableScope.first _ _ _ _ _ passed static))as scopes1.
  pose proof(InductiveStageScopes.constructors _ _ _ _ _ _ _ scopes1 constructors)as scopes2.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[lps[number[parameterCount holesRun]]]].
  change(SourceScopes.Scoped(InductiveBlocks.consBlockCtors(InductiveBlocks.bs_nP(passShape q))(passCtors q)(passEnv q)))in scopes2.
  rewrite <-number in scopes2;fold envC in scopes2.
  destruct(AcceptedPrefixScope.former_closed _ _ _ _ _ _ _ formers)as[formerCount formerClosed].
  destruct(AcceptedPrefixScope.params_closed _ _ _ _ _ context formerClosed)as[paramsClosed paramTypes].
  assert(ctorClosed:forall cs,In cs(passCtors q)->Forall ClassInputClosed.CtorClosed cs).
  { pose proof(InductiveStageScopes.checked_constructors _ _ _ _ _ _ _ constructors)as all.
    intros cs member;apply Forall_forall;intros ca inside.
    exact(proj2(proj2(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)all cs member)ca inside))). }
  pose proof(ClassInputClosed.checked_inputs ops(passEnv q)(passShape q)(passCtors q)(ctxParams ctx)
    (passReading q)(passClasses q)(passFormers q)(ClassInputClosed.scoped_declarations _ scopes1)
    formerCount paramsClosed ctorClosed classes)as initialInputs.
  pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as normals.
  pose proof(ClassInputClosed.normals_inputs _ _ _ _ _ _ _ _ initialInputs normals)as inputs.
  pose proof(SourceRecursorWitness.formers _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as formerRun.
  pose proof(ClassInputClosed.formers_closed _ _ _ _ (ClassInputClosed.scoped_declarations _ scopes2)
    formerClosed inputs formerRun)as generatedFormers.
  assert(tableClosed:Forall(fun e=>Closed(nfType e))(passTable q)).
  { apply Forall_forall;intros e inside.
    exact(proj2(proj1(Forall_forall _ _)(SourcePassTableScope.pass mode fuel env raw rec q static passed)e inside)). }
  pose proof(ClassInputClosed.constructors_closed _ _ _ _ _ _ _ _ _(passFormers q)inputs tableClosed normals
    (SourceRecursorWitness.constructors _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as generatedCtors.
  split.
  - split;[rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),params;exact paramTypes|split].
    + intros s key slot;rewrite(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)in slot|-*.
      assert(sb:s<length(readSlots(passReading q)))by(apply nth_error_Some;rewrite slot;discriminate).
      rewrite ClassMotiveOrder.count_prefix by lia;apply nth_closed;[exact generatedFormers|].
      rewrite(ClassFieldBounds.resultMapM_length _ _ _ _ _ formerRun),
        (ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ normals),
        (proj1(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes)).
      destruct(passReading q)as[ss rs];rewrite ClassReadBounds.classes_length.
      exact(AcceptedPrefixScope.motive_rank_bound ss s key slot).
    + split;[|exact generatedCtors].
      intro c;destruct(Nat.lt_ge_cases c(length(genClasses g)))as[cb|cb].
      * exact(proj1(proj1(Forall_forall _ _)inputs _ (nth_In _ defaultMajor cb))).
      * rewrite nth_overflow by exact cb;constructor.
  - exact generatedFormers.
Qed.
End SourcePassGeneratorClosure.
Print Assumptions SourcePassGeneratorClosure.checked.
