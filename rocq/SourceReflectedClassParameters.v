(** Outside-class parameters are justified by their actual original pin
    checks. Their stored fit is retained at the constructor-model class
    frame, whose equality follows from those same typed arguments. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping SourceClaims SourceIotaCertificates
  CoreReduction CoreKnot SourceModelExtension SourceClassFrameExtension SourceSelectedClassFrame
  SourceSignedContext StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility StoredClassTarget StoredFamilySelection StoredGroupCoordinates
  ClassGeneratedInputs ClassReturnedProperties SourceReturnedClassRows SourceRecursorWitness SourceTargetClasses
  SourceVariableBindings SourceBindingContext SourceOpenBindings HoleMono.
Unset Implicit Arguments.
Module SourceReflectedClassParameters.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping CoreReduction CoreKnot.
Lemma inputs:forall ops envI envC p params ctors rd initial nested table cvs block out g pre gens,
  SourceOpenBindings.Bound params->length params=InductiveBlocks.bs_nP p->
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g pre gens->
  forall c,c<length out->ClassGeneratedInputs.Holds ops envI p params(SourceTargetClasses.major out c).
Proof.
  intros ops envI envC p params ctors rd initial nested table cvs block out g pre gens bounded count classes facts c bound.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[target[targetBound[reading[majorAt[inClass member]]]]].
  pose proof(ClassReturnedProperties.normal_forms(ClassGeneratedInputs.Holds ops envI p params)
    (fun m es h=>h)ops envC p(map cv_type cvs)table initial(genClasses g)
    (ClassGeneratedInputs.checked _ _ _ _ _ _ _ bounded count classes)
    (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as holds.
  exact(proj1(Forall_forall _ _)holds _ inClass).
Qed.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (ctx:NestCtx)(phi:Name->nat)(mode:CheckMode).
Local Abbreviation cval:=(em_cval model).
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H env cval
  (SourceSignedContext.recorded C M H env cval ctx foundation)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis infer_calls:forall fuel d e T,infer(pureKnot mode fuel)env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall fuel d a b,defeq(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall fuel d a b,defeqE(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Theorem realized:forall p params out c xs base fuel,
  ctxNames ctx=InductiveBlocks.memberNames p->length params=InductiveBlocks.bs_nP p->
  ClassGeneratedInputs.Holds(opsAt mode fuel)env p params(SourceTargetClasses.major out c)->
  majorMember(SourceTargetClasses.major out c)=None->
  length xs=InductiveBlocks.rulePrefixAt p c->InductiveBlocks.bs_nP p<=length xs->
  Sat cval env phi(SourceVariableBindings.ContextOf params)
    (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)->
  exists datum cv caps,
    StoredFamilySelection.select env blocks(majorInd(SourceTargetClasses.major out c))=Some datum /\
    StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd(SourceTargetClasses.major out c)))
      (SourceTargetClasses.major out c) /\
    Env_find env(majorInd(SourceTargetClasses.major out c))=Some(CIInd cv caps) /\
    length(majorLevels(SourceTargetClasses.major out c))=length(cv_lparams cv) /\
    let psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels(SourceTargetClasses.major out c))in
    StoredLfpDatum.ParameterSat C M H datum psi(SourceTargetClasses.frame C M H nextval next p out phi base xs c) /\
    StoredLfpDatum.level datum psi=Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros p params out c xs base fuel names count checked outside size enough sat.
  destruct checked as[facts[pins[frames known]]].
  assert(checked:ClassGeneratedInputs.Holds(opsAt mode fuel)env p params(SourceTargetClasses.major out c))
    by(exact(conj facts(conj pins(conj frames known)))).
  assert(arguments:Forall(SourceIotaCertificates.Good env model phi(InductiveBlocks.bs_nP p)
    (SourceVariableBindings.ContextOf params)(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base))
    (majorArgs(SourceTargetClasses.major out c))).
  { apply Forall_forall;intros a member.
    pose proof(proj1(Forall_forall _ _)frames a member)as framed.
    pose proof(SourceVariableBindings.exact_bindings params a(proj1(Forall_forall _ _)known a member))as bindings.
    rewrite count in bindings.
    destruct(SourceBindingContext.context cval env phi(InductiveBlocks.bs_nP p)(SourceVariableBindings.ContextOf params)a
      ltac:(rewrite SourceVariableBindings.context_length;exact count)framed bindings)as[context leaves].
    exact(conj framed(conj context(leaves _ sat))). }
  destruct(SourceSelectedClassFrame.realized C M H env model ctx phi mode foundation infer_calls defeq_calls eager_calls
    TupleExt p out c xs base fuel(SourceVariableBindings.ContextOf params)names facts outside pins size enough
    ltac:(rewrite SourceVariableBindings.context_length;exact count)sat arguments)
    as[datum[cv[caps[chosen[matched[found[arity[satisfied universe]]]]]]]].
  exists datum,cv,caps;split;[exact chosen|split;[exact matched|split;[exact found|split;[exact arity|split;[|exact universe]]]]].
  rewrite(SourceClassFrameExtension.checked C M H TupleExt env model next nextval growth phi(opsAt mode fuel)
    (infer_calls fuel)p params out c base xs count checked outside size enough sat);exact satisfied.
Qed.
End Parameters.
End SourceReflectedClassParameters.
Print Assumptions SourceReflectedClassParameters.realized.
