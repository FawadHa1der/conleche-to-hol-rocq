(** Every constructor in an actual returned major has its exact installed
    constructor entry. This also makes generated constructor names functional. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  NestedConstructorConstruction NestedPassFacts SourceConstructorContext SourceModelExtension
  SourceRecursorWitness SourceReturnedOwnMetadata SourceReturnedClassCoverage SourceReturnedClassRows SourceTargetClasses
  SourceOutsideClassMetadata ContainerCtorLookup BlockFormerLookups.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReturnedConstructorLookup.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Theorem checked:forall c,c<length recs->forall cv nf,
  In(cv,nf)(majorCtors(SourceTargetClasses.major recs c))->exists np,Env_find envC(cv_name cv)=Some(CICtor cv np nf).
Proof.
  intros c bounded cv nf inside.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(majorMember(SourceTargetClasses.major recs c))as[m|]eqn:member.
  - destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c m bounded member)
      as[bound[target metadata]].
    destruct(metadata m member)as[named[levels[args[np[indices[constructors openers]]]]]].
    rewrite constructors in inside.
    destruct(nth_error(passCtors q)m)as[cs|]eqn:row.
    2:{ apply nth_error_None in row;rewrite nth_overflow in inside by exact row;contradiction. }
    rewrite(nth_error_nth _ _ [] row)in inside;apply In_nth_error in inside as[j selected].
    exists(ctxNumParams ctx);exact(proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl raw q out result m cs row j cv nf selected)).
  - destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bounded)
      as[target[targetBound[targetAt[major[inClasses same]]]]].
    destruct(SourceOutsideClassMetadata.pass _ _ _ _ _ passed _ _ context _ _ _
      (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)_ inClasses member)
      as[external[nonquot[count container]]].
    destruct(ContainerCtorLookup.checked(passEnv q)ctx
      ltac:(intro n;rewrite(BlockFormerLookups.context_find _ _ _ _ _ context);reflexivity)
      _ _ _ container cv nf inside)as[np lookup].
    exists np;exact(SourceModelExtension.lookup _ _ _ _
      (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)_ _ lookup).
Qed.
End Constructed.
End SourceReturnedConstructorLookup.
Print Assumptions SourceReturnedConstructorLookup.checked.
