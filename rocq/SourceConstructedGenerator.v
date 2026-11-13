(** Actual constructor-stage outputs supply the generated prefix shape
    and the original parameter openers, with all table and former closure
    obligations recovered at their checked bounded positions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceInstalledInvariant
  SourcePassGeneratorClosure SourcePassContextParameters SourceReturnedBoundedPrefix SourceReturnedClassRows
  SourceReturnedClassCoverage SourceRecursorWitness SourceTargetClasses GeneratedPrefixClosed ClassOpenerCount
  CachedBlockStatic FlatTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedGenerator.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation installed:=(SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior))).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Lemma static:CachedBlockStatic.Holds env.
Proof.
  constructor;[exact(SourceInstalledInvariant.scoped C M H env old installed)|
    exact(SourceInstalledInvariant.rules C M H env old installed)|exact(SourceInstalledInvariant.rhs C M H env old installed)|
    exact(SourceInstalledInvariant.table_scope C M H env old installed)].
Qed.
Theorem closed:GeneratedPrefixClosed.SourceClosed g /\Forall GeneratedPrefixClosed.Closed(genFormerTys g).
Proof.
  exact(SourcePassGeneratorClosure.checked mode fuel env raw(InductiveBlocks.blockRawRec raw)q ctx holes nested block recs g pre gens
    static(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)
    (NestedPassFacts.context _ _ _ _ _ _ _ source)facts).
Qed.
Theorem prefix:forall c,c<length recs->
  InductiveBlocks.rulePrefixAt(passShape q)c=length pre /\
  SourceTargetClasses.prefixDomains(passShape q)recs c=FlatTelescopeAccessibility.readFields 0 pre.
Proof.
  intros c cb;destruct(nth c recs SourceTargetClasses.defaultRow)as[cv[major rhss]]eqn:row.
  assert(selected:nth_error recs c=Some(cv,(major,rhss)))by(rewrite <-row;apply nth_error_nth';exact cb).
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  assert(count:length(passParams q)=InductiveBlocks.bs_nP(passShape q)).
  { rewrite(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed context).
    destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[_[_[np[len _]]]];rewrite len,np;reflexivity. }
  exact(SourceReturnedBoundedPrefix.at_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)facts count(proj1 closed)(proj2 closed)c cv major rhss selected).
Qed.
Theorem openers:forall c,c<length recs->majorOpeners(SourceTargetClasses.major recs c)=ctxParams ctx.
Proof.
  intros c cb;pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
    as[target[bound[reading[major[inClass member]]]]].
  pose proof(ClassOpenerCount.normals _ _ _ _ _ _ _ _
    (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (ClassOpenerCount.classes _ _ _ _ _ _ _ classes))as all.
  rewrite(proj1(Forall_forall _ _)all _ inClass).
  exact(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed(NestedPassFacts.context _ _ _ _ _ _ _ source)).
Qed.
End Constructed.
End SourceConstructedGenerator.
Print Assumptions SourceConstructedGenerator.prefix.
Print Assumptions SourceConstructedGenerator.openers.
