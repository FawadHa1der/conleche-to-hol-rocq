(** Fitting selects a stored root datum by constructor position. The
    actual Result and returned class metadata recover the source
    constructor, its executed class check and its generated RHS. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  NestedConstructorConstruction NestedPassFacts NestedRootData NestedDataRows ClassOwnMetadata
  SourceRecursorWitness SourceReturnedOwnMetadata SourceReturnedClassCoverage SourceTargetClasses
  SourceReturnedConstructorExecution GeneratedCallData.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOwnExecution.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Theorem checked:forall nested block out g pre gens,
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c m j d,c<length out->majorMember(SourceTargetClasses.major out c)=Some m->
  nth_error(nth m data[])j=Some d->
  let target:=GeneratedCallData.classOf(passReading q)c in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  nth_error(majorCtors(SourceTargetClasses.major out c))j=Some(NestedRootData.source d,NestedRootData.arity d) /\
  target<length(genClasses g) /\SourceTargetClasses.major out c=nth target(genClasses g)defaultMajor /\
  nth_error(nth target(genCtors g)[])j=Some x /\
  classCtorOf ops envC(passShape q)(map cv_type(passFormers q))(passReading q)(genClasses g)
    target(NestedRootData.source d,NestedRootData.arity d)=ret x /\
  ctorVal x=NestedRootData.source d /\ctorNumFields x=NestedRootData.arity d /\exists rhs,
  nth_error(snd(snd(nth c out SourceTargetClasses.defaultRow)))j=Some rhs /\
  classGenRule g(classRecOf(readClasses(passReading q))gens)
    (map LParam(cv_lparams(fst(nth c out SourceTargetClasses.defaultRow))))target x=Some rhs.
Proof.
  intros nested block out g pre gens recursors c m j d bound own selected target x.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as facts.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q final result))as classes.
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes recursors c m bound own)
    as[member[targetMember metadata]].
  destruct(metadata m own)as[named[levels[args[np[indices[constructors openers]]]]]].
  assert(sourceAt:nth_error(majorCtors(SourceTargetClasses.major out c))j=
    Some(NestedRootData.source d,NestedRootData.arity d)).
  { rewrite constructors.
    destruct(nth_error data m)as[row|]eqn:rowAt.
    - rewrite(nth_error_nth _ _ [] rowAt)in selected.
      destruct(NestedDataRows.nth_pair _ _ _ _ _(NestedPassFacts.alignment _ _ _ _ _ _ _ facts)m row rowAt)
        as[cs[ctorRow aligned]].
      destruct(NestedDataRows.nth_pair _ _ _ _ _ aligned j d selected)as[[cv nf][ctorAt[source[count checkedDatum]]]].
      rewrite(nth_error_nth _ _ [] ctorRow),source,count;exact ctorAt.
    - apply nth_error_None in rowAt;rewrite nth_overflow in selected by exact rowAt.
      destruct j;discriminate. }
  split;[exact sourceAt|].
  exact(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes recursors
    c j(NestedRootData.source d)(NestedRootData.arity d)bound sourceAt).
Qed.
End Constructed.
End SourceConstructedOwnExecution.
Print Assumptions SourceConstructedOwnExecution.checked.
