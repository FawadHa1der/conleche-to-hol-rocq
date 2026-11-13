(** Actual former installation keeps every external stored mutual family
    disjoint from the new block. Constructor insertion can therefore
    reindex its positivity context without changing any external query. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity NestedPosDeriv NestedContextReindex
  NestedContextLookup NestedContextRecords SourceNodeRuns NestedPosRecords FormerCheckFacts FormerLookupFacts FormerOutsideLookup
  StoredLfpDatum StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport ConstructorBasisFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExternalContextGrowth.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem fresh_names:forall ops old raw rec first cvs p ctx holes,
  checkBlockInds ops old raw rec=ret(first,(cvs,p))->blockNestCtx p cvs(Env_find first)=ret(ctx,holes)->
  forall n,In n(ctxNames ctx)->Env_find old n=None.
Proof.
  intros ops old raw rec first cvs p ctx holes accepted context n member.
  rewrite <-(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context)in member.
  apply in_map_iff in member as[cv[<- inside]];apply In_nth_error in inside as[j chosen].
  destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))j cv chosen)
    as[ms[hm[checked level]]].
  exact(proj1(checkConstantVal_inv _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ checked)))))).
Qed.
Section Context.
Variables(V:Type)(old first:Env)(ops:CheckerOps)(raw:InductiveBlocks.BlockShape)(rec:bool)
  (cvs:list ConstantVal)(p:InductiveBlocks.BlockShape)(ctx:NestCtx)(holes:list Expr)
  (np:nat)(css:list(list(ConstantVal*nat)))(blocks:list(StoredLfpDatum.Data V)).
Hypothesis accepted:checkBlockInds ops old raw rec=ret(first,(cvs,p)).
Hypothesis context:blockNestCtx p cvs(Env_find first)=ret(ctx,holes).
Hypothesis growth:NestedContextLookup.Extends(Env_find old)(Env_find first).
Hypothesis ctor_names:StoredContainerGrowth.ConstructorNames old.
Hypothesis families:StoredCoverageTransport.AllFamilies old blocks.
Hypothesis metadata:StoredCoverageTransport.Metadata old blocks.
Hypothesis lengths:forall datum,In datum blocks->length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Definition next:=InductiveBlocks.consBlockCtors np css first.
Definition next_context:=NestedContextReindex.withFind ctx(Env_find next).
Hypothesis constructor_growth:NestedContextLookup.Extends(Env_find first)(Env_find next).
Lemma context_find:ctxFind ctx=Env_find first.
Proof. exact(FormerLookupFacts.context_find _ _ _ _ _ context). Qed.
Lemma no_new:NestedContextLookup.NoNewInd(ctxFind ctx)(Env_find next).
Proof. rewrite context_find;intros n cv caps found;exact(ConstructorBasisFacts.block_back css np first n(CIInd cv caps)I found). Qed.
Lemma lookup_growth:NestedContextLookup.Extends(ctxFind ctx)(Env_find next).
Proof. rewrite context_find;exact constructor_growth. Qed.
Theorem complete:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->
  Forall(fun c=>exists ci,ctxFind ctx c=Some ci)(caps_ctors caps).
Proof.
  intros n cv caps found outside;rewrite context_find in found|-*.
  rewrite(FormerOutsideLookup.checked _ _ _ _ _ _ _ _ _ accepted context n outside)in found.
  apply Forall_forall;intros c member;destruct(proj1(Forall_forall _ _)(ctor_names n cv caps found)c member)as[ci earlier].
  exists ci;exact(growth c ci earlier).
Qed.
Theorem separated:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps).
Proof.
  intros n cv caps found outside nonquot;rewrite context_find in found.
  rewrite(FormerOutsideLookup.checked _ _ _ _ _ _ _ _ _ accepted context n outside)in found.
  destruct(families n cv caps found nonquot)as[datum[recorded[m[bound name]]]].
  pose proof(metadata(StoredCoverageTransport.context old)(fun _=>eq_refl)datum recorded)as information.
  assert(names:caps_all caps=StoredLfpDatum.names datum).
  { apply(StoredContainerCoverage.all_names old _ datum information m bound cv caps);rewrite name;exact found. }
  rewrite names;apply Forall_forall;intros c member;apply In_nth_error in member as[i chosen].
  assert(index:i<StoredLfpDatum.members datum).
  { rewrite <-(lengths datum recorded);apply nth_error_Some;rewrite chosen;discriminate. }
  destruct(StoredContainerCoverage.constructors old _ datum information i index)as[nparams[entries[container rest]]].
  destruct(StoredContainerCoverage.container_find _ _ _ _ container)as[cv'[caps' visible]].
  change(Env_find old(StoredLfpDatum.member datum i)=Some(CIInd cv' caps'))in visible.
  unfold StoredLfpDatum.member in visible;rewrite(nth_error_nth _ _ NAnon chosen)in visible.
  destruct(Name_mem c(ctxNames ctx))eqn:own;[|reflexivity].
  apply FormerCheckFacts.name_mem_true in own;pose proof(fresh_names _ _ _ _ _ _ _ _ _ accepted context c own);congruence.
Qed.
Theorem derivation:forall checkOps checkedEnv j ts,PosD checkOps checkedEnv ctx j ts->
  PosD checkOps checkedEnv next_context j ts.
Proof.
  intros;apply NestedContextLookup.derivation;[exact lookup_growth|exact no_new|exact complete|exact separated|assumption].
Qed.
Theorem context_records:forall checkOps checkedEnv table ts,SourceNodeRuns.Forest checkOps checkedEnv ctx ts->
  NestedPosRecords.TreeRec checkOps checkedEnv ctx table ts<->
  NestedPosRecords.TreeRec checkOps checkedEnv next_context table ts.
Proof.
  intros;apply NestedContextRecords.trees.
  - apply NestedContextLookup.ind_view;[exact lookup_growth|exact no_new].
  - exact(NestedContextLookup.container ctx(Env_find next)lookup_growth no_new complete).
  - exact(NestedContextLookup.group_mates ctx(Env_find next)lookup_growth no_new complete separated).
  - assumption.
Qed.
End Context.
End SourceExternalContextGrowth.
Print Assumptions SourceExternalContextGrowth.derivation.
