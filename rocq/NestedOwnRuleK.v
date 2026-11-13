(** A K flag on an actual own rule forces exactly one nullary source constructor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot
  NestedConstructorConstruction NestedPassFacts BlockHoleFacts FormerLookupFacts ConstructorGroupFacts
  SourceRecursorWitness SourceReturnedClassCoverage SourceReturnedOwnMetadata SourceTargetClasses
  ClassOwnMetadata StoredRuleOrigins.
From ConLeche Require Import NestedOwnRuleOrigins NestedFinalReadings AcceptedBlockMetadata
  CheckedRuleK StoredKLinks UnitlikeFieldShape SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOwnRuleK.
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
Theorem checked:forall c cv major rhss m,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=Some m->
  forall rule,In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  rr_k rule=true->exists ctor,majorCtors major=[(ctor,0)] /\rr_nfields rule=0.
Proof.
  intros c cv major rhss m row own rule member isK.
  destruct(NestedOwnRuleOrigins.source_rule C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts c cv major rhss m row own rule member)
    as(mb&j&ctor&nf&rhs&cs&ctorRow&ctorAt&majorCtor&ruleAt&rhsAt&lookup&name&fields&params&body&plain).
  pose proof(NestedFinalReadings.ctor_runs C M H env old mode fuel decl raw q out result m cs ctorRow)as sumRun.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ sumRun)j ctor nf ctorAt)
    as[sorts[sortAt checked]].
  assert(names:map cv_name(passFormers q)=ctxNames ctx)
    by(exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)).
  assert(formerBound:m<length(passFormers q))by(apply(f_equal (@length Name))in names;rewrite length_map in names;lia).
  assert(formerAt:nth_error(passFormers q)m=Some(nth m(passFormers q)InductiveBlocks.defaultCV))by(apply nth_error_nth';exact formerBound).
  assert(formerName:cv_name(nth m(passFormers q)InductiveBlocks.defaultCV)=nth m(ctxNames ctx)NAnon).
  { assert(atName:nth_error(ctxNames ctx)m=Some(cv_name(nth m(passFormers q)InductiveBlocks.defaultCV)))
      by(rewrite <-names,nth_error_map,formerAt;reflexivity).
    symmetry;exact(nth_error_nth _ _ NAnon atName). }
  assert(unique:NoDup(ctxNames ctx)).
  { eapply NestedFinalReadings.names_unique with(decl:=decl);eassumption. }
  pose proof(AcceptedBlockMetadata.former_lookup _ _ _ _ _ _ _ _ _ block_run context_run unique m _ formerAt)as foundFormer.
  rewrite formerName in foundFormer.
  pose proof(SourceModelExtension.lookup _ _ _ _
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result))_ _ foundFormer)as currentFormer.
  destruct(CheckedRuleK.accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked member isK
    ltac:(rewrite name;exact lookup)currentFormer)as[zero caps].
  destruct(StoredKLinks.block_caps _ _ _ caps)as[one[prop[only rawRow]]].
  assert(memberBound:m<length(InductiveBlocks.bs_members(passShape q))).
  { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))in mb.
    unfold InductiveBlocks.memberNames in mb;rewrite length_map in mb;exact mb. }
  assert(pairAt:nth_error(combine(InductiveBlocks.bs_members(passShape q))(passFormers q))m=
    Some(nth m(InductiveBlocks.bs_members(passShape q))InductiveBlocks.defaultMember,nth m(passFormers q)InductiveBlocks.defaultCV)).
  { apply UnitlikeFieldShape.combine_at;apply nth_error_nth';assumption. }
  assert(singleRow:nth_error(passCtors q)m=Some[(only,0)]).
  { rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),nth_error_map,pairAt.
    cbn[option_map fst];rewrite rawRow;reflexivity. }
  assert(bound:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceReturnedClassCoverage.class_run _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))facts c m bound
      ltac:(rewrite selected;exact own))as[_[_ metadata]].
  rewrite selected in metadata;destruct(metadata m own)as[_[_[_[_[_[ctors _]]]]]].
  exists only;split;[rewrite ctors;exact(nth_error_nth _ _ [] singleRow)|rewrite fields;exact zero].
Qed.
End Source.
End NestedOwnRuleK.
Print Assumptions NestedOwnRuleK.checked.
