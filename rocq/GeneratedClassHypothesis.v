(** The actual graph predecessor function supplies each generated IH.
    The call-row membership and fitting arguments build the predecessor
    witness; target typing is kept explicit until actual hCand assembly. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockRecursor HoleMono HoleFrame RecursiveHypothesis RecursiveSlotModel
  StoredLfpDatum SourceTargetClasses SourceClassPoint GeneratedCallData GeneratedClassMinor
  GeneratedCallIHReading NestedNodeCalls UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassHypothesis.
Import BlockInstallation BlockRecursors.
Section Typing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:ClassGen)(rd:ClassRead)(phi:Name->nat)(base:nat->V).
Local Abbreviation point:=(SourceClassPoint.point C M own blocks env p rows phi).
Definition type(q:GeneratedCallData.Data)xs fs bound:=RecursiveHypothesis.piArgs C M H cval env phi
  (HoleMonotonicity.consList(xs++fs)base)(GeneratedCallData.domains q)
  (fun args=>bound(GeneratedCallData.targetValue C M H cval env phi point base q xs fs args)).
Theorem typed:forall xs c j fs q indices carrier bound,
  In q(GeneratedCallData.data g rd c j)->
  (forall args,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)(GeneratedCallData.domains q)args->
    P.mem C(GeneratedCallData.targetValue C M H cval env phi point base q xs fs args)
      (UnionRecursion.unionSet C M(length rows)indices carrier))->
  (forall z,P.mem C z(UnionRecursion.unionSet C M(length rows)indices carrier)->IsTy(bound z))->
  forall F,P.mem C F(P.piSet C M
    (NestedNodeCalls.classPredecessors C M(length rows)indices carrier
      (GeneratedCallData.Calls C M H cval env phi point base(GeneratedCallData.data g rd)xs)(c,(j,fs)))bound)->
  P.mem C(GeneratedClassMinor.hypothesis C M H own blocks cval env p rows phi base q xs fs F)(type q xs fs bound).
Proof.
  intros xs c j fs q indices carrier bound listed targets boundTyped F graph.
  unfold GeneratedClassMinor.hypothesis,type;apply RecursiveHypothesis.holeFam_mem_piArgs.
  - intros args fit;apply(P.app_mem_piSet M H _ _ F _ graph).
    apply(P.mem_sep M H);split;[exact(targets args fit)|].
    exists q;split;[exact listed|exists args;split;[exact fit|reflexivity]].
  - intros args fit;exact(boundTyped _ (targets args fit)).
Qed.
Theorem domain:forall q xs fs bound motive,
  (forall args,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)(GeneratedCallData.domains q)args->
    bound(GeneratedCallData.targetValue C M H cval env phi point base q xs fs args)=
    SpineModel.apps motive
      (map(interp cval env phi(GeneratedCallData.valuation base xs fs args))(GeneratedCallData.indices q)++
        [interp cval env phi(GeneratedCallData.valuation base xs fs args)(GeneratedCallData.applied q)]))->
  type q xs fs bound=GeneratedCallIHReading.domain C M H cval env phi q motive(HoleMonotonicity.consList(xs++fs)base).
Proof.
  intros q xs fs bound motive readings;unfold type,GeneratedCallIHReading.domain.
  apply(RecursiveSlotModel.types_congr C M H cval env phi);exact readings.
Qed.
End Typing.
End GeneratedClassHypothesis.
Print Assumptions GeneratedClassHypothesis.typed.
