(** Exact generated IH lambdas, aligned with retained checked recursive
    slots. Unlike IH type rows, all value rows are evaluated immediately
    after the constructor fields, with no prior-IH binder offset. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc U4Slots FlatBlockAccess IndexedCtor RecursiveMinor
  FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths
  RecursiveImageFrames RecursivePathCount GeneratedSlotList GeneratedMinorReading GeneratedSlotReading RecursiveSlotModel FlatRecursor TupleTower
  GeneratedPrefixReading BlockParameterValues CtorReturn FieldInvariants FieldWalkFacts FlatFieldTelescope GrowingSlotReading GeneratedLambdaReading GeneratedMinorResolution EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRuleSlotReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths.
Theorem actual_value:forall g recOf rlvls x dep fvs ws ctx ids d l row s f r pvars,
  nth_error(GeneratedSlotList.rows x)l=Some row->GeneratedSlotList.Matches ctx ids d row s->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->ClosedImages f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->recOf(fst(snd row))=Some r->
  let image:=imagesAfter f(hiAt ctx 0)(firstn(RecursiveMinor.slotIndex s)fvs)in
  let endpoint:=dep+ctorNumFields x in
  let vs:=restoredVars image(hiAt ctx 0+RecursiveMinor.slotIndex s)endpoint(RecursiveMinor.slotDomains s)in
  let opened:=replaceFVars(imagesAfter image(hiAt ctx 0+RecursiveMinor.slotIndex s)vs)(RecursiveMinor.slotLeaf s)in
  GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep(RecursiveMinor.slotIndex s)=
    Some(Some(closeLams(map fvarTypeD vs)endpoint
      (mkAppN(mkAppN(EConst r rlvls)pvars)(skipn(majorNumParams(nth(fst(snd row))(genClasses g)defaultMajor))(getAppArgs opened)++
        [mkAppN(nth(RecursiveMinor.slotIndex s)fvs defaultExpr)vs])))).
Proof.
  intros g recOf rlvls x dep fvs ws ctx ids d l[i[cls tele]]s f r pvars hr[hsidx[hs[ht htele]]]hfields hleaf hc hlen hopen hwalk hws hrec;cbn[fst snd]in *;cbn zeta.
  rewrite hwalk,(targetPiDomsWith_restored _ _ _ _ _ hfields hleaf hc hlen(openers_closed dep fvs hopen))in hws.
  inversion hws;subst ws.
  destruct hs as[hk[hkind[hn hp]]].
  pose proof(openedDomains_nth _ (hiAt ctx 0)f fvs hlen(RecursiveMinor.slotIndex s)(RecursiveMinor.slotNormal s)hn)as hnf.
  assert(himage:ClosedImages(imagesAfter f(hiAt ctx 0)(firstn(RecursiveMinor.slotIndex s)fvs))).
  { apply imagesAfter_closed;[exact hc|apply forall_firstn;exact(openers_closed dep fvs hopen)]. }
  destruct(GeneratedSlotList.rows_member _ _ _ _(nth_error_In _ _ hr))as[hidx hkrow].
  unfold GeneratedLambdaReading.ihGenerate;rewrite hsidx,(nth_error_nth _ _ FieldOrdinary hkrow);rewrite <-hsidx,(nth_error_nth _ _ defaultExpr hnf),<-htele.
  rewrite(ihParts_path ctx ids _ _ _ _ _ hp _ (dep+ctorNumFields x)g cls himage);cbn[optionBind fst snd];rewrite hrec;cbn[optionBind].
  rewrite mkAppN_app;reflexivity.
Qed.
Theorem restored_row_resolves:forall env x dep fvs ws ctx d f i nf,
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->ClosedImages f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->GeneratedMinorResolution.Resolves env(ctorWalked x)->
  nth_error(FlatBlockAccessibility.datumNormals d)i=Some nf->
  GeneratedMinorResolution.Resolves env(replaceFVars(imagesAfter f(hiAt ctx 0)(firstn i fvs))nf).
Proof.
  intros env x dep fvs ws ctx d f i nf hfields hleaf hc hlen hopen hwalk hws hresolved hn.
  pose proof(GeneratedMinorResolution.walked_domains fvs(ctorWalked x)ws hws env
    (GeneratedMinorResolution.openers_resolve fvs dep hopen env)hresolved)as hdomains.
  rewrite hwalk,(targetPiDomsWith_restored _ _ _ _ _ hfields hleaf hc hlen(openers_closed dep fvs hopen))in hws.
  inversion hws;subst ws.
  pose proof(openedDomains_nth _ (hiAt ctx 0)f fvs hlen i nf hn)as hnf.
  rewrite Forall_forall in hdomains;exact(hdomains _ (nth_error_In _ _ hnf)).
Qed.
End GeneratedRuleSlotReading.
Print Assumptions GeneratedRuleSlotReading.actual_value.
