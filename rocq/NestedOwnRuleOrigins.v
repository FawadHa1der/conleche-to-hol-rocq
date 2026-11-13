(** Own stored rules retain the actual checked constructor row, parameter
    count and generated RHS position in the nested construction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot
  NestedConstructorConstruction NestedPassFacts BlockHoleFacts FormerLookupFacts ConstructorGroupFacts
  SourceRecursorWitness SourceReturnedClassCoverage SourceReturnedOwnMetadata SourceTargetClasses
  ClassOwnMetadata StoredRuleOrigins.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOwnRuleOrigins.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Source.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ source.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ source.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ source.
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Lemma ctor_count:length(passCtors q)=length(ctxNames ctx).
Proof.
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),length_map,length_combine.
  pose proof(f_equal (@length Name)(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run))as hn.
  rewrite length_map in hn.
  pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))as he.
  apply(f_equal (@length Name))in he;unfold InductiveBlocks.memberNames in he;rewrite length_map in he;lia.
Qed.
Theorem source_rule:forall c cv major rhss m,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=Some m->
  forall rule,In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  m<length(ctxNames ctx) /\
  exists j ctor nf rhs cs,
    nth_error(passCtors q)m=Some cs /\nth_error cs j=Some(ctor,nf) /\
    nth_error(majorCtors major)j=Some(ctor,nf) /\
    nth_error(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)j=Some rule /\
    nth_error rhss j=Some rhs /\Env_find envC(cv_name ctor)=Some(CICtor ctor(ctxNumParams ctx)nf) /\
    rr_ctor rule=cv_name ctor /\rr_nfields rule=nf /\rr_ctorParams rule=ctxNumParams ctx /\rr_rhs rule=rhs /\rr_fire rule=FirePlain.
Proof.
  intros c cv major rhss m row own rule member.
  assert(bound:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceReturnedClassCoverage.class_run _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))facts c m bound
      ltac:(rewrite selected;exact own))as[mb[target metadata]].
  rewrite selected in metadata.
  destruct(metadata m own)as[indName[levels[args[params[indices[ctors openers]]]]]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[names[lps[np rest]]].
  assert(mbound:m<length(ctxNames ctx)).
  { rewrite names;unfold InductiveBlocks.memberNames,InductiveBlocks.blockK in *;rewrite length_map;exact mb. }
  split;[exact mbound|].
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ member)as[j[ctor[nf[rhs[jrule[jctor[jrhs[name[fields[numParams[body fire]]]]]]]]]]].
  exists j,ctor,nf,rhs,(nth m(passCtors q)[]).
  assert(ctorRow:nth_error(passCtors q)m=Some(nth m(passCtors q)[]))by(apply nth_error_nth';rewrite ctor_count;exact mbound).
  assert(ctorAt:nth_error(nth m(passCtors q)[])j=Some(ctor,nf))by(rewrite <-ctors;exact jctor).
  pose proof(proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl raw q out result
    m _ ctorRow j ctor nf ctorAt))as lookup.
  rewrite own in fire;rewrite params,<-np in numParams.
  repeat split;assumption.
Qed.
End Source.
End NestedOwnRuleOrigins.
Print Assumptions NestedOwnRuleOrigins.source_rule.
