(** Proof-free motive bounds and minor steps for the actual generated
    class graph. IH functions use the real GeneratedCallData domains and
    targets, and slot positions follow the source class reader. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck HoleMono HoleFrame TaggedSum TupleTower UnionRec
  StoredLfpDatum SourceTargetClasses SourceCanonicalClasses SourceClassPoint GeneratedCallData.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassMinor.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition motivePosition g rd c:=genNumParams g+
  match motiveSlot(mkClassRead(genSlots g)[])(GeneratedCallData.classOf rd c)with Some s=>s|None=>0 end.
Definition minorPosition g rd c j:=genNumParams g+
  match classMinorSlot(mkClassRead(genSlots g)[])(GeneratedCallData.classOf rd c)
    (cv_name(ctorVal(GeneratedCallData.constructor g rd c j)))with inr(s,_)=>s|inl _=>0 end.
Section Value.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:ClassGen)(rd:ClassRead)(phi:Name->nat)(base:nat->V).
Local Abbreviation datum:=(SourceCanonicalClasses.datum own blocks env rows).
Local Abbreviation psi:=(SourceCanonicalClasses.levels env rows phi).
Local Abbreviation member:=(SourceCanonicalClasses.member own blocks env p rows).
Definition arity c:=length(StoredLfpDatum.indexFields(datum c)(member c)(psi c)).
Definition motiveValue(xs:list V)c:=nth(motivePosition g rd c)xs(P.pt C M).
Definition minorValue(xs:list V)c j:=nth(minorPosition g rd c j)xs(P.pt C M).
Definition motive xs c index major:=SpineModel.apps(motiveValue xs c)(TupleTowers.projList C M(arity c)index++[major]).
Definition boundAt xs z:=TaggedSums.natFibre C M
  (fun c=>motive xs c(P.sfst C M(P.ssnd C M z))(P.ssnd C M(P.ssnd C M z)))(P.sfst C M z).
Definition hypothesis(q:GeneratedCallData.Data)(xs fs:list V)(F:V):=
  MemberHoleFrames.holeFam C M H cval env phi(HoleMonotonicity.consList(xs++fs)base)(GeneratedCallData.domains q)
    (fun args=>P.app C M F(GeneratedCallData.targetValue C M H cval env phi
      (SourceClassPoint.point C M own blocks env p rows phi)base q xs fs args)).
Definition hypotheses xs c j fs F:=map(fun q=>hypothesis q xs fs F)(GeneratedCallData.data g rd c j).
Definition stepAt xs(e:nat*(nat*list V))F:=SpineModel.apps(minorValue xs(fst e)(fst(snd e)))
  (snd(snd e)++hypotheses xs(fst e)(fst(snd e))(snd(snd e))F).
Theorem bound_tagged:forall xs c index major,
  boundAt xs(UnionRecursion.tagged C M c index major)=motive xs c index major.
Proof.
  intros;unfold boundAt,UnionRecursion.tagged;rewrite !(P.sfst_kpair M H),!(P.ssnd_kpair M H),!(P.sfst_kpair M H).
  apply(TaggedSums.natFibre_vnat C M H).
Qed.
Theorem motive_selected:forall xs c s,
  motiveSlot(mkClassRead(genSlots g)[])(GeneratedCallData.classOf rd c)=Some s->
  motiveValue xs c=nth(genNumParams g+s)xs(P.pt C M).
Proof. intros;unfold motiveValue,motivePosition;rewrite H0;reflexivity. Qed.
Theorem minor_selected:forall xs c j s ihs,
  classMinorSlot(mkClassRead(genSlots g)[])(GeneratedCallData.classOf rd c)
    (cv_name(ctorVal(GeneratedCallData.constructor g rd c j)))=ret(s,ihs)->
  minorValue xs c j=nth(genNumParams g+s)xs(P.pt C M).
Proof. intros;unfold minorValue,minorPosition;rewrite H0;reflexivity. Qed.
Theorem hypothesis_app:forall q xs fs F args,
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)(GeneratedCallData.domains q)args->
  SpineModel.apps(hypothesis q xs fs F)args=P.app C M F(GeneratedCallData.targetValue C M H cval env phi
    (SourceClassPoint.point C M own blocks env p rows phi)base q xs fs args).
Proof. intros;apply(MemberHoleFrames.holeFam_app C M H cval env phi);exact H0. Qed.
End Value.
End GeneratedClassMinor.
Print Assumptions GeneratedClassMinor.bound_tagged.
Print Assumptions GeneratedClassMinor.hypothesis_app.
