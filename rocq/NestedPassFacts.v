(** Full nested pass inputs, including exact constructor data and final
    table provenance, are extracted from the executed source pass. Name
    uniqueness is transported through the actual former/constructor loops;
    auxiliary container records remain in the returned table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockTail CoreKnot CachedBlockStatic
  FormerCheckFacts BlockHoleFacts ConstructorGroupFacts NestedRootData NestedConstructorOutputs SourceNestedPassData.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPassFacts.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Record Facts ops env raw q ctx holes data:Prop:={
  formers:checkBlockInds ops env raw(InductiveBlocks.blockRawRec raw)=ret(passEnv q,(passFormers q,passShape q));
  groups:checkBlockCtors ops(passEnv q)(passEnv q)(passShape q)(combine(InductiveBlocks.bs_members(passShape q))(passFormers q))=
    ret(passCtors q,passSorts q);
  context:blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes);
  alignment:Forall2(Forall2(NestedRootData.Matches ops(passEnv q)ctx holes))(passCtors q)data;
  uniform:nestUniform ctx(passCtors q)=ret tt;
  absolute:checkAbsCtorSortsAll ops(passEnv q)ctx(passCtors q)(map(map(NestedConstructorOutputs.output ctx))data)=ret tt;
  recorded:Forall(Forall(fun d=>In(NestedRootData.record ctx d)(passTable q)))data;
  kinds:passKinds q=map(map fst)(map(map(NestedConstructorOutputs.output ctx))data);
  normals:passNormals q=map(map snd)(map(map(NestedConstructorOutputs.output ctx))data)
}.
Theorem extract:forall mode fuel env raw q,CachedBlockStatic.Holds env->NoDup(InductiveBlocks.memberNames raw)->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw(InductiveBlocks.blockRawRec raw)=ret q->
  exists ctx holes data,Facts(CoreKnot.opsAt mode fuel)env raw q ctx holes data.
Proof.
  intros mode fuel env raw q static unique run.
  destruct(SourceNestedPassData.pass mode fuel env raw(InductiveBlocks.blockRawRec raw)q static unique run)
    as[ctx[holes[data[outputs[context_run[matching[in_table[equal[kind_eq[normal_eq abs_run]]]]]]]]]].
  subst outputs;pose proof run as executed;unfold checkBlockPass in executed.
  apply bind_ok in executed as[[env1[cvs p]][former_run executed]];apply bind_ok in executed as[[ctors sorts][group_run executed]].
  apply bind_ok in executed as[[ctx' holes'][ctx_run executed]];apply bind_ok in executed as[[reading classes][class_run executed]].
  apply bind_ok in executed as[[ks[nfs mid]][positive executed]];apply bind_ok in executed as[final[seed_run executed]].
  inversion executed;subst q;cbn[passShape passFormers passEnv]in context_run;rewrite ctx_run in context_run;inversion context_run;subst ctx' holes'.
  unfold checkBlockPositivity in positive;rewrite ctx_run in positive;cbn[bind ret fst snd]in positive.
  apply bind_ok in positive as[[][uniform_run positive]].
  exists ctx,holes,data;constructor;assumption.
Qed.
Lemma combine_rows:forall ms cvs,length ms=length cvs->
  map(fun q:InductiveBlocks.MemberShape*ConstantVal=>InductiveBlocks.ms_ctors(fst q))(combine ms cvs)=map InductiveBlocks.ms_ctors ms.
Proof.
  induction ms;intros[|cv cvs]count;cbn[length]in count;try discriminate;[reflexivity|].
  cbn[combine map];rewrite IHms by lia;reflexivity.
Qed.
Section Names.
Variables(ops:CheckerOps)(env:Env)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(ctx:NestCtx)(holes:list Expr)(data:list(list NestedRootData.Datum)).
Hypothesis facts:Facts ops env raw q ctx holes data.
Lemma same_members:InductiveBlocks.bs_members(passShape q)=InductiveBlocks.bs_members raw.
Proof. exact(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _(formers _ _ _ _ _ _ _ facts)))). Qed.
Theorem context_names:ctxNames ctx=InductiveBlocks.memberNames raw.
Proof.
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(context _ _ _ _ _ _ _ facts))).
  unfold InductiveBlocks.memberNames;rewrite same_members;reflexivity.
Qed.
Theorem same_constructors:concat(passCtors q)=InductiveBlocks.allCtors raw.
Proof.
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _(groups _ _ _ _ _ _ _ facts))).
  rewrite combine_rows.
  - unfold InductiveBlocks.allCtors;rewrite same_members;reflexivity.
  - pose proof(f_equal(@length Name)(proj1(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _(formers _ _ _ _ _ _ _ facts))))as count.
    unfold InductiveBlocks.memberNames in count;rewrite !length_map in count;rewrite same_members;lia.
Qed.
Theorem names_unique:Name_nodup(InductiveBlocks.memberNames raw)=true->NoDup(ctxNames ctx).
Proof. intro unique;rewrite context_names;apply FormerCheckFacts.name_nodup_true;exact unique. Qed.
Theorem constructors_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(InductiveBlocks.allCtors raw))=true->
  Name_nodup(map(fun ca=>cv_name(fst ca))(concat(passCtors q)))=true.
Proof. rewrite same_constructors;exact(fun h=>h). Qed.
End Names.
End NestedPassFacts.
Print Assumptions NestedPassFacts.extract.
