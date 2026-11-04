(** Scope of every actual generated IH lambda. Retained recursive paths
    and canonical prefix variables supply the bounds; no generated-body
    scoping conclusion is assumed by the RHS reading bridge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono FlatPosAcc U4Slots
  FlatBlockAccess RecursiveMinor GeneratedSlotList GeneratedRuleValues GeneratedRuleSlotReading GeneratedLambdaReading
  GeneratedMinorScopes GeneratedIHTypeReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath
  RestoredPathDomains RestoredFieldPaths RecursiveImageFrames BlockRecursorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRuleScopes.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths.
Lemma closeLams_scope:forall fs dep body,ConstructorU4Slots.FieldsScoped dep fs->Scoped(dep+length fs)body->
  Scoped dep(closeLams fs dep body).
Proof.
  induction fs as[|f fs ih];intros dep body hfs hr;[simpl;rewrite Nat.add_0_r in hr;exact hr|].
  destruct hfs as[[hf hb]hfs].
  assert(hrest:Scoped(S dep)(closeLams fs(S dep)body))by(apply ih;[exact hfs|replace(S dep+length fs)with(dep+length(f::fs))by(simpl;lia);exact hr]).
  destruct hrest as[hff hbb];destruct(FlatPositivityAcc.abstract1_bounds _ dep 0 hff ltac:(lia))as[haf hab].
  unfold Scoped;cbn[closeLams fvarRange bvarBound];split;lia.
Qed.
Theorem row_scoped:forall g recOf rlvls x dep fvs ws ctx ids d l row s f ih,
  nth_error(GeneratedSlotList.rows x)l=Some row->GeneratedSlotList.Matches ctx ids d row s->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  ClosedImages f->SafeImages(hiAt ctx 0)dep f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->length fvs=ctorNumFields x->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  length(genParams g)=genNumParams g->(forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws(GeneratedLambdaReading.prefixVars g dep)dep(fst row)=Some(Some ih)->
  Scoped(dep+ctorNumFields x)ih.
Proof.
  intros g recOf rlvls x dep fvs ws ctx ids d l[i[cls tele]]s f ih hr hm hfs hleaf hc hs hlen hcount hopen hwalk hws hparams hvars hih.
  destruct(GeneratedSlotList.rows_member _ _ _ _(nth_error_In _ _ hr))as[hib hk].
  assert(hex:exists r,recOf cls=Some r).
  { unfold GeneratedLambdaReading.ihGenerate in hih;cbn[fst]in hih;rewrite(nth_error_nth _ _ FieldOrdinary hk)in hih.
    destruct(ihParts _ _ _ _ _)as[[vs args]|];try discriminate;cbn[optionBind]in hih;destruct(recOf cls)as[r|];try discriminate;exists r;reflexivity. }
  destruct hex as[r hrec].
  pose proof(GeneratedRuleSlotReading.actual_value g recOf rlvls x dep fvs ws ctx ids d l(i,(cls,tele))s f r
    (GeneratedLambdaReading.prefixVars g dep)hr hm hfs hleaf hc hlen hopen hwalk hws hrec)as he.
  rewrite(proj1 hm)in he;rewrite hih in he;inversion he;subst ih;clear he;cbn zeta.
  destruct hm as[hidx[[hk'[hkind[hn hp]]][hmember htele]]];cbn[fst snd]in hidx;subst i.
  assert(hi:RecursiveMinor.slotIndex s<length fvs)by(rewrite hlen;apply nth_error_Some;rewrite hn;discriminate).
  assert(hclosed:ClosedImages(imagesAfter f(hiAt ctx 0)(firstn(RecursiveMinor.slotIndex s)fvs))).
  { apply imagesAfter_closed;[exact hc|apply forall_firstn;exact(openers_closed dep fvs hopen)]. }
  pose proof(GeneratedMinorScopes.prefix_safe fvs(hiAt ctx 0)dep f(RecursiveMinor.slotIndex s)0 hopen hs ltac:(lia))as hsafe.
  rewrite Nat.add_0_r,hcount in hsafe.
  destruct(RestoredPathDomains.reopened_scope _ _ _ _ _ _ _ hp _ _ hclosed hsafe)as[hfields hresult].
  apply closeLams_scope;[exact hfields|rewrite length_map,restoredVars_length].
  apply(GeneratedIHTypeReading.body_scoped _ _ _ _ _ _ _ _
    (leafPath_open _ _ _ _ _ _ _ hp _ _ hclosed)hresult).
  - destruct(GeneratedRuleValues.prefix_scoped g dep r rlvls hparams hvars)as[ha hb];split;lia.
  - destruct(GeneratedMinorScopes.openers_nth fvs dep hopen(RecursiveMinor.slotIndex s)(nth(RecursiveMinor.slotIndex s)fvs defaultExpr)
      ltac:(apply nth_error_nth';exact hi))as[ty ->];split;cbn[fvarRange bvarBound];lia.
Qed.
Theorem ihs_scoped:forall g recOf rlvls x dep fvs ws ctx ids d slots f ihs,
  Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)slots->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  ClosedImages f->SafeImages(hiAt ctx 0)dep f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->length fvs=ctorNumFields x->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  length(genParams g)=genNumParams g->(forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws(GeneratedLambdaReading.prefixVars g dep)dep)(seq 0(ctorNumFields x))=Some ihs->
  Forall(Scoped(dep+ctorNumFields x))ihs.
Proof.
  intros g recOf rlvls x dep fvs ws ctx ids d slots f ihs hm hfs hleaf hc hs hlen hcount hopen hwalk hws hparams hvars hihs.
  pose proof(GeneratedRuleValues.rows _ _ _ _ _ _ _ _ _ _ hihs)as hrows.
  apply Forall_forall;intros ih hi;apply In_nth_error in hi as[l hl].
  destruct(GeneratedMinorScopes.forall2_nth _ _ _ _ _ hrows l ih hl)as[row[hr hgen]].
  destruct(BlockRecursorFacts.Forall2_nth_error _ _ _ _ _ hm l row hr)as[s[hslot hsok]].
  exact(row_scoped g recOf rlvls x dep fvs ws ctx ids d l row s f ih hr hsok hfs hleaf hc hs hlen hcount hopen hwalk hws hparams hvars hgen).
Qed.
End GeneratedRuleScopes.
Print Assumptions GeneratedRuleScopes.ihs_scoped.
