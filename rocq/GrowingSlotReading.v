(** Each actual generated IH value reads as the old graph's guarded
    recursive slot even after recursor names have been installed. The
    old source checker and the later expression environment are separate;
    resolved restored domains are transported through actual growth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ReadNameSupport Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  IndexedCtor FlatFieldTelescope TelescopeRecursiveCalls RecursiveHypothesis RecursiveMinor FlatRecursor
  TupleTower CurriedIndexRecursor FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath
  GeneratedIHTypeReading GeneratedIHValueReading RecursiveIndexFit RecursiveSlotModel GrowingIHValueReading GeneratedMinorResolution EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingSlotReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Section Slots.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Hypothesis growth:EnvironmentGrowth.Grows env cval env' cval'.
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Variables(m j:nat)(d:FlatBlockAccessibility.CtorDatum)(xs:list V)(s:RecursiveMinor.Slot).
Hypothesis member:m<k.
Hypothesis datum:nth_error(data m)j=Some d.
Hypothesis fitted:HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs.
Hypothesis slot:RecursiveMinor.SlotOk ctx ids d s.
Local Abbreviation dep:=(hiAt ctx 0+RecursiveMinor.slotIndex s).
Local Abbreviation source:=(RecursiveSlotModel.source C M H cval env phi ctx w u ids params data xs s).
Local Abbreviation path:=(RecursiveMinor.slotDomains s).
Local Abbreviation leaf:=(RecursiveMinor.slotLeaf s).
Lemma root_below:ctxNumParams ctx+RecursiveMinor.slotTarget s<dep.
Proof.
  destruct slot as[hk[hkind[hn hp]]].
  pose proof(proj1(TelescopeRecursiveCalls.checked_leaf_path C M H cval env phi ops ctx ids data
    whnf_reading checked scoped former_arity m d(RecursiveMinor.slotIndex s)(RecursiveMinor.slotKind s)
    (RecursiveMinor.slotTarget s)(RecursiveMinor.slotNormal s)member(nth_error_In _ _ datum)hk hkind hn))as ht.
  unfold hiAt;lia.
Qed.
Theorem value_read:forall f dt target name us ps recPrefix field rec,
  ClosedImages f->SafeImages dep dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f dep dt source target->
  GeneratedMinorResolution.Resolves env(replaceFVars f(RecursiveMinor.slotNormal s))->
  f(ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name us)ps)->Scoped dt recPrefix->Scoped dt field->
  interp cval' env' phi target(readAt dt recPrefix)=
    CurriedIndexRecursor.value C M H cval env phi u ids params carrier rec(RecursiveMinor.slotTarget s)->
  interp cval' env' phi target(readAt dt field)=RecursiveSlotModel.field C M xs s->
  let vs:=restoredVars f dep dt path in let opened:=replaceFVars(imagesAfter f dep vs)leaf in
  interp cval' env' phi target(readAt dt(closeLams(map fvarTypeD vs)dt
    (mkAppN recPrefix(skipn(length ps)(getAppArgs opened)++[mkAppN field vs]))))=
  RecursiveMinor.slotValue C M H cval env phi ctx w u ids params data xs
    (P.graph C rec(RecursiveHypothesis.pred C M H cval env phi ctx w u ids params data(m,(j,xs))))s.
Proof.
  intros f dt target name us ps recPrefix field rec hc hs hl hresolve hr hrec hf hrread hfread;cbn zeta.
  etransitivity.
  - exact(GrowingIHValueReading.ih_value_read C M H cval cval' env env' phi growth ctx ids dep(RecursiveMinor.slotNormal s)path leaf(RecursiveMinor.slotTarget s)
      (proj2(proj2(proj2 slot)))root_below f dt source target name us ps recPrefix field hc hs hl hresolve hr hrec hf).
  - unfold ST in hrread,hfread;rewrite hrread,hfread.
    exact(RecursiveSlotModel.recursive_function C M H cval env phi ops ctx w u ids params data
      whnf_reading checked scoped graded former_arity m j d xs member datum fitted s slot rec).
Qed.
End Slots.
End GrowingSlotReading.
Print Assumptions GrowingSlotReading.value_read.
