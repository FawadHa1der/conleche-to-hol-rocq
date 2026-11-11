(** Exact recursor metadata recovered from the same accepted pass and
    constructed-model witness. Class positions need not be member positions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  GeneralBlockConstruction GeneralBlockRecursorConstruction SourceFlatPassWitness SourceRecursorWitness
  FormerCheckFacts FormerLookupFacts BlockHoleFacts ConstructorGroupFacts
  SourcePassClasses ClassOwnMetadata RecursorBatchFacts AcceptedRuleLayout StoredRuleOrigins.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockRecursorRuns.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Eta.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:GeneralBlockConstruction.Result C M H env old ops rawp q out).
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Variable witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation g:=(GeneralBlockRecursorConstruction.generator C M H env old ops rawp q out result decl witness).
Local Abbreviation pre:=(GeneralBlockRecursorConstruction.prefix C M H env old ops rawp q out result decl witness).
Local Definition recfacts:=GeneralBlockRecursorConstruction.facts C M H env old ops rawp q out result decl witness.
Lemma gen_params:genParams g=ctxParams ctx.
Proof. exact(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma gen_np:genNumParams g=ctxNumParams ctx.
Proof.
  rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts).
  exact(eq_sym(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts)).
Qed.
Lemma prefix_run:prefixBinders g=Some pre.
Proof. exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Hypothesis pass:checkBlockPass ops env rawp isRec=ret q.
Lemma classes:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(passReading q,passClasses q).
Proof. exact(proj2(SourcePassClasses.checked _ _ _ _ _ _ pass context_run)). Qed.
Lemma own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))(genClasses g).
Proof.
  eapply ClassOwnMetadata.classesNfs_own.
  - exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes).
  - exact(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts).
Qed.
Lemma ctor_count:length ctors=k.
Proof.
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),length_map,length_combine.
  pose proof(f_equal (@length Name)(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run))as hn.
  rewrite length_map in hn.
  pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))as he.
  apply(f_equal (@length Name))in he;unfold InductiveBlocks.memberNames in he;rewrite length_map in he;lia.
Qed.
Lemma ctor_unique:NoDup(map(fun ca=>cv_name(fst ca))(concat ctors)).
Proof.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hc rest].
  apply FormerCheckFacts.name_nodup_true.
  exact(SourceFlatPassWitness.constructors_unique _ _ _ _ _ _ _ _ facts hc).
Qed.
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Local Abbreviation gens:=(GeneralBlockRecursorConstruction.signatures C M H env old ops rawp q out result decl witness).
Local Abbreviation envR:=(GeneratedRecursorCheck.classFeR p(genClasses g)gens(readClasses(passReading q))env2).
Theorem entry:forall i cv major rhss m,nth_error entries i=Some(cv,(major,rhss))->majorMember major=Some m->
  ClassOwnMetadata.Own p ctors(ctxParams ctx)major.
Proof.
  intros i cv major rhss m hi hm.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)i cv major rhss hi)
    as[c[hcv[hcl[hmajor hrun]]]].
  assert(hbound:c<length(genClasses g)).
  { destruct(Nat.lt_ge_cases c(length(genClasses g)));[assumption|rewrite hmajor,nth_overflow in hm by assumption;discriminate]. }
  rewrite hmajor;exact(proj1(Forall_forall _ _)own _ (nth_In _ _ hbound)).
Qed.
Theorem layout:forall i cv major rhss m,nth_error entries i=Some(cv,(major,rhss))->majorMember major=Some m->m<k->
  InductiveBlocks.rulePrefixAt p i=length pre /\
  InductiveBlocks.majorIdxAt p i=length pre+length(ids m) /\
  majorNumParams major=ctxNumParams ctx /\majorNumIndices major=length(ids m).
Proof.
  intros i cv major rhss m hi hm hb.
  eapply AcceptedRuleLayout.entry with(env0:=env)(rawp:=rawp)(isRec:=isRec)(holes:=holes)(ctors:=ctors)
    (g:=g)(classes:=readClasses(passReading q))(gens:=gens)(envR:=envR).
  all:first[eassumption|exact block_run|exact context_run|exact own|exact gen_params|exact gen_np|exact prefix_run|exact index_fields|
    exact(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)].
Qed.
End Eta.
End GeneralBlockRecursorRuns.
Print Assumptions GeneralBlockRecursorRuns.layout.
