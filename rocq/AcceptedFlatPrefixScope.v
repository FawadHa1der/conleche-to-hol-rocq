(** Prefix scoping for the actual flat inductive recursor batch. All
    generator-input closure is derived from original declaration checks,
    source environment scope, and the retained positivity derivations.
    No caller-supplied generated-prefix scope remains in this interface. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck BlockRecursorFacts OpenTyping FlatPosMono U4Slots FlatBlockAccess CtorDataExtraction FlatRecordedData
  GeneratedPrefixClosed ClassInputClosed AcceptedPrefixScope FlatTableClosed InductiveStageScopes SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedFlatPrefixScope.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(ops:CheckerOps)(env0 env1:Env)(model1:EnvModel env1)(phi:Name->nat)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(ids:nat->list Expr)(sort:Level)(prop large:bool)
  (sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)(g:ClassGen)(tys:list Expr).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(InductiveBlocks.bs_nP p)ctors env1).
Local Abbreviation table:=(FlatRecordedData.block ctx ctors dss).
Hypothesis scopes0:SourceScopes.Scoped env0.
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis ctor_count:length ctors=length(ctxNames ctx).
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis formers_run:resultMapM(classFormerTy env2 cvs)ms=ret tys.
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis whnf:WhnfTypeReading(em_cval model1)env1 phi ops.
Hypothesis scoped:forall m,m<length(ctxNames ctx)->forall d,In d(nth m dss[])->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis gen_types:genFormerTys g=tys.
Lemma source_scopes:SourceScopes.Scoped env1 /\ SourceScopes.Scoped env2.
Proof.
  assert(h1:SourceScopes.Scoped env1)by(exact(InductiveStageScopes.formers _ _ _ _ _ _ _ scopes0 block_run)).
  split;[exact h1|apply InductiveStageScopes.constructors_cons;[exact h1|]].
  apply Forall_forall;intros cs hc;apply In_nth_error in hc as[m hm];
    exact(InductiveStageScopes.checked_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hm)).
Qed.
Lemma table_closed:Forall(fun e=>GeneratedPrefixClosed.Closed(nfType e))table.
Proof.
  destruct(AcceptedPrefixScope.former_closed _ _ _ _ _ _ _ block_run)as[hlen hcv].
  destruct(AcceptedPrefixScope.params_closed _ _ _ _ _ context_run hcv)as[hparams _].
  apply(FlatTableClosed.block_closed_bounded C M H(em_cval model1)env1 phi ops ctx holes whnf hparams ctors outs dss alignment).
  - destruct(ConstructorDataExtraction.triple_lengths _ _ _ _ _ _ _ alignment);lia.
  - exact scoped.
Qed.
Theorem source_closed:GeneratedPrefixClosed.SourceClosed g.
Proof.
  destruct source_scopes as[h1 h2];exact(AcceptedPrefixScope.source_closed ops env0 env1 env2 rawp p isRec cvs ctx holes ctors ids sort prop large sortss
    rd initial ms table g tys block_run context_run ctor_runs h1 h2 classes_run normals_run classctors_run formers_run table_closed
    gen_classes gen_params gen_slots gen_types).
Qed.
Theorem checked_scope:forall k rc incoming c cv pre,prefixBinders g=Some pre->genPrefix g=pre->
  classRecTyOk ops env2 g k rc incoming c=ret cv->ConstructorU4Slots.FieldsScoped 0 pre.
Proof.
  intros k rc incoming c cv pre hp he hr;
    exact(GeneratedPrefixClosed.checked_prefix_scope ops env2 g k rc incoming c cv pre hp he source_closed hr).
Qed.
Theorem batch_scope:forall incoming classes gens pre,prefixBinders g=Some pre->genPrefix g=pre->
  classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)incoming classes=ret gens->
  ConstructorU4Slots.FieldsScoped 0 pre.
Proof.
  intros incoming classes gens pre hp he hr.
  assert(hnon:InductiveBlocks.bs_recs p<>[]).
  { intro hz;pose proof classes_run as hc;unfold checkBlockClasses in hc;apply bind_ok in hc as[rd'[hread hc]];
      apply unwrap_ok in hread;unfold classRead in hread;rewrite hz in hread;discriminate. }
  destruct(InductiveBlocks.bs_recs p)as[|rc rcs];[contradiction|].
  destruct incoming as[|cv incoming];[discriminate|];destruct classes as[|c classes];[discriminate|].
  cbn[classRecTysOk]in hr;apply bind_ok in hr as[generated[hg hr]].
  exact(checked_scope _ rc cv c generated pre hp he hg).
Qed.
End Accepted.
End AcceptedFlatPrefixScope.
Print Assumptions AcceptedFlatPrefixScope.batch_scope.
