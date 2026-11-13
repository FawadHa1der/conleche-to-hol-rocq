(** The actual generated RHS call function is the graph predecessor
    function at exactly the same raw indices and major. Fitting is kept
    on raw lists, so the proof also covers erased Prop index tuples. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockRecursor HoleMono HoleFrame RecursiveSlotModel
  StoredLfpDatum SourceTargetClasses SourceCanonicalClasses SourceClassPoint
  GeneratedCallData GeneratedCallRuntime GeneratedClassMinor GeneratedClassRecursorValue
  NestedNodeCalls UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassRuntime.
Section Runtime.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:BlockRecursors.ClassGen)(rd:BlockRecursors.ClassRead)(phi:Name->nat)(base:nat->V)
  (outLevel:nat)(boundAt:list V->V->V)(stepAt:list V->nat*(nat*list V)->V->V).
Local Abbreviation point:=(SourceClassPoint.point C M own blocks env p rows phi).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own blocks cval env p rows phi base).
Local Abbreviation recursor:=(GeneratedClassRecursorValue.recursor C M H own blocks cval env p rows g rd phi base outLevel boundAt stepAt).
Local Abbreviation predecessors:=(GeneratedClassRecursorValue.predecessors C M H own blocks cval env p rows g rd phi base).
Local Abbreviation atPrefix:=(GeneratedClassRecursorValue.atPrefix C M H own blocks cval env p rows g rd phi base outLevel boundAt stepAt).
Local Abbreviation indexFit:=(GeneratedClassRecursorValue.indexFit C M H own blocks cval env p rows phi base).
Definition rawIndices q xs fs args:=map(interp cval env phi(GeneratedCallData.valuation base xs fs args))(GeneratedCallData.indices q).
Definition rawMajor q xs fs args:=interp cval env phi(GeneratedCallData.valuation base xs fs args)(GeneratedCallData.applied q).
Theorem hypothesis:forall xs c j fs q,
  In q(GeneratedCallData.data g rd c j)->
  (forall args,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)(GeneratedCallData.domains q)args->
    GeneratedCallData.callee q<length rows /\
    SourceCanonicalClasses.guard C M H own cval env p rows phi base xs(GeneratedCallData.callee q) /\
    indexFit xs(GeneratedCallData.callee q)(rawIndices q xs fs args) /\
    P.mem C(rawMajor q xs fs args)(P.app C M(carrier xs(GeneratedCallData.callee q))(point(GeneratedCallData.callee q)(rawIndices q xs fs args))))->
  GeneratedCallRuntime.value C M H cval env phi q(atPrefix xs(GeneratedCallData.callee q))(HoleMonotonicity.consList(xs++fs)base)=
  GeneratedClassMinor.hypothesis C M H own blocks cval env p rows phi base q xs fs
    (P.graph C(recursor xs)(predecessors xs(c,(j,fs)))).
Proof.
  intros xs c j fs q listed typed.
  unfold GeneratedCallRuntime.value,GeneratedClassMinor.hypothesis;apply(RecursiveSlotModel.functions_congr C M H cval env phi).
  intros args fit;destruct(typed args fit)as[bounded[guard[indexed major]]].
  change(SpineModel.apps(atPrefix xs(GeneratedCallData.callee q))(rawIndices q xs fs args++[rawMajor q xs fs args])=
    P.app C M(P.graph C(recursor xs)(predecessors xs(c,(j,fs))))
      (GeneratedCallData.targetValue C M H cval env phi point base q xs fs args)).
  etransitivity;[exact(GeneratedClassRecursorValue.atPrefix_app C M H own blocks cval env p rows g rd phi base outLevel boundAt stepAt
    xs(GeneratedCallData.callee q)(rawIndices q xs fs args)(rawMajor q xs fs args)indexed major)|].
  symmetry;apply(P.app_graph M H).
  apply(P.mem_sep M H);split.
  - unfold GeneratedCallData.targetValue;apply(UnionRecursion.tagged_mem C M H).
    + exact bounded.
    + exact(GeneratedClassRecursorValue.index_member C M H own blocks cval env p rows phi base xs
        (GeneratedCallData.callee q)(rawIndices q xs fs args)guard indexed).
    + exact major.
  - exists q;split;[exact listed|exists args;split;[exact fit|reflexivity]].
Qed.
End Runtime.
End GeneratedClassRuntime.
Print Assumptions GeneratedClassRuntime.hypothesis.
