(** Runtime arities are the exact counts validated by the source type
    loop. The prefix and index split used in semantic iota therefore agrees
    with the stored major index and rule-prefix metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts ClassOwnMetadata FormerCheckFacts BlockHoleFacts AcceptedFormerDomains
  AcceptedPrefixScope GeneratedRuleApplication.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedRuleLayout.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Layout.
Variables(ops:CheckerOps)(env0 env1 env2 envR:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(g:ClassGen)(pre:list Expr)(ids:nat->list Expr)
  (classes:list nat)(gens:list ConstantVal)(out:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))(genClasses g).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))classes=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2 envR g(classRecOf classes gens)gens classes=ret out.
Theorem entry:forall i cv major rhss m,nth_error out i=Some(cv,(major,rhss))->
  majorMember major=Some m->m<length(ctxNames ctx)->
  InductiveBlocks.rulePrefixAt p i=length pre /\
  InductiveBlocks.majorIdxAt p i=length pre+length(ids m) /\
  majorNumParams major=ctxNumParams ctx /\ majorNumIndices major=length(ids m).
Proof.
  intros i cv major rhss m hout hm hmb.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules_run i cv major rhss hout)as[c[hcv[hcl[hmajor hrr]]]].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ types_run i cv hcv)as[rc[incoming[c'[hrc[hinc[hcl' ht]]]]]].
  rewrite hcl in hcl';inversion hcl';subst c'.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht)as[htarget[hp[hi rest]]].
  assert(hparams:length(genParams g)=genNumParams g).
  { rewrite gen_params,gen_np;exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))). }
  pose proof(GeneratedRuleApplication.prefix_length _ _ prefix_run hparams)as hpre.
  assert(hmember:majorMember(nth c(genClasses g)defaultMajor)=Some m)by(rewrite <-hmajor;exact hm).
  assert(hc:c<length(genClasses g)).
  { destruct(Nat.lt_ge_cases c(length(genClasses g)));[assumption|rewrite nth_overflow in hmember by assumption;discriminate]. }
  pose proof(proj1(Forall_forall _ _)own _ (nth_In(genClasses g)defaultMajor hc)m hmember)as[_[_[_[hnp more]]]].
  assert(hcvlen:length cvs=length(ctxNames ctx)).
  { rewrite(proj1(AcceptedPrefixScope.former_closed _ _ _ _ _ _ _ block_run)),(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));
      unfold InductiveBlocks.blockK,InductiveBlocks.memberNames;rewrite length_map;reflexivity. }
  assert(hformer:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV))by(apply nth_error_nth';rewrite hcvlen;exact hmb).
  destruct(AcceptedFormerDomains.own_telescope _ _ _ _ _ _ _ block_run _ _ _ context_run _ _ own c m _ hmember hformer)
    as[s[_[_[hindices _]]]].
  rewrite <-(index_fields m _ hformer)in hindices.
  unfold InductiveBlocks.rulePrefixAt,InductiveBlocks.majorIdxAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec hrc).
  split;[lia|split;[lia|split;[rewrite hmajor,hnp;exact(eq_sym(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))|rewrite hmajor;exact hindices]]].
Qed.
End Layout.
End AcceptedRuleLayout.
Print Assumptions AcceptedRuleLayout.entry.
