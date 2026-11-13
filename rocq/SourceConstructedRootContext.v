(** Candidate root holes satisfy the actual accepted annotations in both
    constructed models. Constructor growth transports this particular
    satisfied context; no global checker-service transport is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Tuple
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot BlockHoleFacts FormerCheckFacts FormerLookupFacts
  NestedConstructorConstruction NestedPassFacts NestedRootContext NestedStoredDatum NestedStoredFieldReading
  NestedStoredFields NestedStageReadings StoredLfpDatum SourceInstalledInvariant SourceModelExtension SourceModelContext
  SourceVariableBindings HoleFrame HoleMono StoredIndexedFrame AcceptedIndexBounds.
Unset Implicit Arguments.
Module SourceConstructedRootContext.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q final result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q final result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q final result).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl raw q final result).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m(passFormers q)InductiveBlocks.defaultCV)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(AcceptedIndexBounds.level ctx rows m)).
Theorem arities:forall phi m,m<length(ctxNames ctx)->
  length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0.
Proof.
  intros phi m bound.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as facts.
  pose proof(NestedPassFacts.formers _ _ _ _ _ _ _ facts)as formerRun.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as contextRun.
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ formerRun contextRun)as names.
  assert(selected:nth_error(passFormers q)m=Some(nth m(passFormers q)InductiveBlocks.defaultCV)).
  { apply nth_error_nth';rewrite <-names,length_map in bound;exact bound. }
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ formerRun)as[rawNames[members[params items]]].
  destruct(items m _ selected)as[member[atMember[tele sort]]].
  change(length(ids m)=nth m(ctxNumIndices ctx)0).
  rewrite(NestedRootContext.index_counts _ _ _ _ _ contextRun).
  assert(index:nth m(InductiveBlocks.nIdxs(passShape q))0=InductiveBlocks.ms_nIdx member).
  { apply nth_error_nth;unfold InductiveBlocks.nIdxs;rewrite members,nth_error_map,atMember;reflexivity. }
  rewrite index;cbn beta.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)))),params.
  exact(proj1(proj2(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ tele))).
Qed.
Variables(installed:SourceInstalledInvariant.Holds C M H env old)(verified:verifiedChecks mode=true).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Theorem satisfied:forall phi params Y,StoredLfpDatum.ParameterSat C M H own phi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
    (StoredLfpDatum.indices C M H own phi params)Y->
  let sigma:=StoredLfpDatum.frame C M H own phi params Y in
  Sat(em_cval first)(passEnv q)phi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))sigma /\
  Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))sigma.
Proof.
  intros phi params Y parameterSat typed sigma.
  assert(frame:sigma=MemberHoleFrames.frame C M H(em_cval first)(passEnv q)phi(length(ctxNames ctx))(u phi)ids params Y).
  { apply TupleExt;intro i;exact(StoredIndexedFrame.member C M H(em_cval first)(passEnv q)phi _ _ _ params Y i). }
  assert(oldSat:Sat(em_cval first)(passEnv q)phi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))sigma).
  { rewrite frame.
    exact(proj1(NestedStoredFieldReading.satisfied C M H env old mode fuel decl raw q final result
      installed verified TupleExt phi params parameterSat _ _
      (MemberHoleFrames.accRel_refl C M H(em_cval first)(passEnv q)phi(Level_eval phi(ctxSort ctx))
        (length(ctxNames ctx))(u phi)ids params Y typed))). }
  split;[exact oldSat|].
  exact(SourceModelContext.satisfied(passEnv q)envC(em_cval first)(em_cval middle)
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q final result))
    _ _ _ oldSat).
Qed.
End Constructed.
End SourceConstructedRootContext.
Print Assumptions SourceConstructedRootContext.satisfied.
