(** The accepted former/constructor/class stages establish all syntactic
    inputs of the generated prefix scope theorem. The retained normal table's
    closure is the remaining lower-level input, supplied from the positivity
    derivation in FlatTableClosed; there is no prefix-scoping conclusion kit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  GeneratedPrefixClosed ClassInputClosed ClassMajorFacts ClassFieldBounds ClassReadBounds ClassMotiveOrder
  AcceptedFormerDomains FormerCheckFacts FlatConstructorInstall ConstructorGroupFacts CtorCheckFacts
  BlockHoleFacts SourceScopes U4Slots.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedPrefixScope.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck GeneratedPrefixClosed ClassInputClosed.
Lemma former_closed:forall ops env rawp isRec env' cvs p,
  checkBlockInds ops env rawp isRec=ret(env',(cvs,p))->
  length cvs=InductiveBlocks.blockK p /\ Forall(fun cv=>Closed(cv_type cv))cvs.
Proof.
  intros ops env rawp isRec env' cvs p hr;
    destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hr)as[hn[hm[hp hitems]]];split.
  - pose proof(f_equal(@length Name)hn)as hl;unfold InductiveBlocks.memberNames in hl;rewrite !length_map in hl;
      unfold InductiveBlocks.blockK;rewrite hm;exact hl.
  - apply Forall_forall;intros cv hc;apply In_nth_error in hc as[i hi];destruct(hitems i cv hi)as[ms[hms[ht hsort]]].
    exact(proj2(FlatConstructorInstallation.checkConstantVal_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht)))))).
Qed.
Lemma params_closed:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  Forall(fun cv=>Closed(cv_type cv))cvs->Forall Closed(ctxParams ctx) /\ Forall Closed(map fvarTypeD(ctxParams ctx)).
Proof.
  intros p cvs find ctx holes hr hc;unfold blockNestCtx in hr;
    apply bind_ok in hr as[cv[hcv hr]];apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]];
    inversion hr;subst ctx holes;apply unwrap_ok in hcv,hp;cbn[ctxParams].
  assert(hc':Closed(cv_type cv)).
  { apply(proj1(Forall_forall _ _)hc);destruct cvs;[discriminate|inversion hcv;left;reflexivity]. }
  destruct(open_closed _ _ _ _ _ hp hc')as[hd[hv ht]];auto.
Qed.
Lemma constructors_closed:forall ops env0 env ctx cvs(ids:nat->list Expr)sort prop large ctors sortss,
  (forall m cs,nth_error ctors m=Some cs->
    checkSumCtors ops env0 env(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large
      (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m))->
  forall cs,In cs ctors->Forall CtorClosed cs.
Proof.
  intros ops env0 env ctx cvs ids sort prop large ctors sortss hr cs hc;
    apply In_nth_error in hc as[m hm];pose proof(hr m cs hm)as hrun;
    destruct(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun)as[_ hitems].
  apply Forall_forall;intros[cv nf]hin;apply In_nth_error in hin as[j hj];destruct(hitems j cv nf hj)as[us[hu hc]].
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as[_[hchecked _]].
  exact(proj2(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hchecked)).
Qed.
Lemma motive_rank_bound:forall ss s key,nth_error ss s=Some(Motive key)->
  ClassReadBounds.motiveCount(firstn s ss)<ClassReadBounds.motiveCount ss.
Proof.
  induction ss;intros[|s]key hs;try discriminate.
  - cbn[nth_error]in hs;inversion hs;subst;cbn[firstn ClassReadBounds.motiveCount filter isMotive length];lia.
  - specialize(IHss s key hs);unfold ClassReadBounds.motiveCount in *;destruct a;cbn[firstn filter isMotive length];lia.
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1 env2:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(ids:nat->list Expr)
  (sort:Level)(prop large:bool)(sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)
  (table:list NestCtorNf)(g:ClassGen)(tys:list Expr).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis scopes1:SourceScopes.Scoped env1.
Hypothesis scopes2:SourceScopes.Scoped env2.
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis formers_run:resultMapM(classFormerTy env2 cvs)ms=ret tys.
Hypothesis table_closed:Forall(fun e=>Closed(nfType e))table.
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis gen_types:genFormerTys g=tys.
Theorem source_closed:SourceClosed g.
Proof.
  destruct(former_closed _ _ _ _ _ _ _ block_run)as[hlen hcv].
  destruct(params_closed _ _ _ _ _ context_run hcv)as[hps hpds].
  pose proof(constructors_closed _ _ _ _ _ _ _ _ _ _ _ ctor_runs)as hctors.
  pose proof(checked_inputs ops env1 p ctors(ctxParams ctx)rd initial cvs(scoped_declarations _ scopes1)hlen hps hctors classes_run)as hinitial.
  pose proof(normals_inputs _ _ _ _ _ _ _ _ hinitial normals_run)as hms.
  pose proof(formers_closed env2 cvs ms tys(scoped_declarations _ scopes2)hcv hms formers_run)as htys.
  pose proof(ClassInputClosed.constructors_closed ops env2 p(map cv_type cvs)rd ms table initial(genCtors g)cvs hms table_closed normals_run classctors_run)as hctors'.
  split;[rewrite gen_params;exact hpds|split].
  - intros s key hs;rewrite gen_slots in hs|-*;rewrite gen_types.
    assert(hslen:s<length(readSlots rd))by(apply nth_error_Some;rewrite hs;discriminate).
    rewrite ClassMotiveOrder.count_prefix by lia;apply nth_closed;[exact htys|].
    rewrite(ClassFieldBounds.resultMapM_length _ _ _ _ _ formers_run),(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ normals_run),
      (proj1(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes_run)).
    destruct rd as[ss rs];rewrite ClassReadBounds.classes_length;exact(motive_rank_bound ss s key hs).
  - split.
    + intro c;rewrite gen_classes;destruct(Nat.lt_ge_cases c(length ms))as[hc|hc].
      * exact(proj1(proj1(Forall_forall _ _)hms _ (nth_In ms defaultMajor hc))).
      * rewrite nth_overflow by exact hc;constructor.
    + exact hctors'.
Qed.
Theorem checked_scope:forall k rc incoming c cv pre,prefixBinders g=Some pre->genPrefix g=pre->
  classRecTyOk ops env2 g k rc incoming c=ret cv->ConstructorU4Slots.FieldsScoped 0 pre.
Proof. intros;apply(checked_prefix_scope ops env2 g k rc incoming c cv pre);assumption||exact source_closed. Qed.
End Accepted.
End AcceptedPrefixScope.
Print Assumptions AcceptedPrefixScope.checked_scope.
