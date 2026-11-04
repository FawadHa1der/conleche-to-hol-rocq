(** Construct the complete finite recursive-slot family from actual class
    rules and retained positivity data. All choices are finite and occur
    in Prop; this adds no functional-choice or primitive-model assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts OpenTyping FlatPosMono
  FlatBlockAccess CtorDataExtraction FlatRecordedData BlockHoleFacts PrefixRestoration
  ClassOwnMetadata ClassMajorFacts BlockPrefixPositions ClassCtorFacts FormerCheckFacts
  GeneratedSlotList GeneratedSlotModel RecursiveMinor RecordedMinorSelection StagedSlotModel.
Import ListNotations.
Unset Implicit Arguments.
Module FiniteSlotConstruction.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Lemma finite:forall A(default:A)(P:nat->A->Prop)k,(forall i,i<k->exists a,P i a)->
  exists xs,forall i,i<k->P i(nth i xs default).
Proof.
  intros A default P k hp.
  destruct(GeneratedSlotList.choose_list nat A P(seq 0 k)ltac:(intros i hi;apply hp;apply in_seq in hi;lia))as[xs hs].
  exists xs;intros i hi;assert(hseq:nth_error(seq 0 k)i=Some i).
  { rewrite nth_error_seq;assert(hb:(i<?k)=true)by(apply Nat.ltb_lt;exact hi);rewrite hb;reflexivity. }
  destruct(BlockRecursorFacts.Forall2_nth_error _ _ _ _ _ hs i i hseq)as[x[hx hr]].
  rewrite(nth_error_nth _ _ default hx);exact hr.
Qed.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env classenv:Env)(phi:Name->nat)(ops:CheckerOps)
  (ctx:NestCtx)(holes:list Expr)(p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)
  (ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(g:ClassGen)(rd:ClassRead)(initial ms:list TargetMajor).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation table:=(FlatRecordedData.block ctx ctors dss).
Hypothesis context_run:blockNestCtx p cvs(Env_find env)=ret(ctx,holes).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))ctors outs dss.
Hypothesis classes_run:checkBlockClasses ops env p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops classenv p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops classenv p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis unique:NoDup(map(fun ca=>cv_name(fst ca))(concat ctors)).
Hypothesis names_unique:Name_nodup(ctxNames ctx)=true.
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis rules:forall c m,majorMember(nth c ms defaultMajor)=Some m->m<k->forall x,In x(nth c(genCtors g)[])->
  exists recOf levels rhs,classGenRule g recOf levels c x=Some rhs.
Lemma own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Proof.
  apply(ClassOwnMetadata.classesNfs_own ops classenv p(map cv_type cvs)table initial ms ctors(ctxParams ctx));
    [exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes_run)|exact normals_run].
Qed.
Lemma coverage:ClassMajorFacts.Coverage k ms.
Proof.
  assert(hk:k=InductiveBlocks.blockK p).
  { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames;rewrite length_map;reflexivity. }
  rewrite hk,(BlockPrefixPositions.coverage_member_map _ ms initial(ClassMajorFacts.classesNfs_memberMap _ _ _ _ _ _ _ normals_run)).
  exact(ClassMajorFacts.checked_coverage _ _ _ _ _ _ _ classes_run).
Qed.
Definition At m j ss:=forall d,nth_error(data m)j=Some d->forall c cs cv nf recorded x,
  nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  classCtorOf ops classenv p(map cv_type cvs)rd ms c(cv,nf)=ret x->
  Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)ss.
Lemma choose_datum:forall m j,m<k->j<length(data m)->exists ss,At m j ss.
Proof.
  intros m j hm hj;set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
  assert(hd:nth_error(data m)j=Some d)by(apply nth_error_nth';exact hj).
  destruct(RecordedMinorSelection.datum_selection ops env classenv ctx holes p ctors outs dss(map cv_type cvs)rd ms(genCtors g)
    alignment classctors_run own coverage unique m j d hm hd)as[c[cs[cv[nf[recorded[x[pos[ihs[hc[hcs[hcv[hmatch[htable[hclass[hminor[hin huniq]]]]]]]]]]]]]]]].
  destruct(rules c m hc hm x hin)as[recOf[levels[rhs hg]]].
  destruct(StagedSlotModel.checked C M H cval env classenv phi ops ctx ids whnf arity
    p(map cv_type cvs)(ctxParams ctx)ctors rd initial ms c(cv,nf)x table holes recorded d g recOf levels rhs
    (proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))names_unique classes_run normals_run hmatch
    (scoped m hm d(nth_error_In _ _ hd))
    (fun e he=>proj2(PrefixRestoration.parameters_scoped _ _ _ _ _ context_run e he))hclass
    (RecordedMinorSelection.table_unique _ _ _ _ _ _ _ alignment unique)htable hg)as[ss[hslots hok]].
  exists ss;unfold At;intros d' hd' c' cs' cv' nf' recorded' x' hcs' hcv' hc' hmatch' hclass'.
  rewrite hd in hd';inversion hd';subst d';rewrite hcs in hcs';inversion hcs';subst cs';rewrite hcv in hcv';inversion hcv';subst cv' nf'.
  pose proof(BlockPrefixPositions.classOf_nth k ms coverage m c hm hc)as hcc.
  rewrite(BlockPrefixPositions.classOf_nth k ms coverage m c' hm hc')in hcc;inversion hcc;subst c'.
  rewrite hclass in hclass';inversion hclass';subst x';exact hslots.
Qed.
Theorem family:exists sss:list(list(list RecursiveMinor.Slot)),forall m j d,m<k->nth_error(data m)j=Some d->
  forall c cs cv nf recorded x,nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->
  majorMember(nth c ms defaultMajor)=Some m->ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  classCtorOf ops classenv p(map cv_type cvs)rd ms c(cv,nf)=ret x->
  Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(nth j(nth m sss[])[]).
Proof.
  assert(hgroups:forall m,m<k->exists ss:list(list RecursiveMinor.Slot),forall j,j<length(data m)->At m j(nth j ss[])).
  { intros m hm;apply finite;intros j hj;exact(choose_datum m j hm hj). }
  destruct(finite _ [](fun m ss=>forall j,j<length(data m)->At m j(nth j ss[]))k hgroups)as[sss hsss].
  exists sss;intros m j d hm hd;apply(hsss m hm j).
  - apply nth_error_Some;rewrite hd;discriminate.
  - exact hd.
Qed.
End Construction.
End FiniteSlotConstruction.
Print Assumptions FiniteSlotConstruction.family.
