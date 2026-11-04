(** A recursive field's source binder count is determined by its retained
    positivity path. This fact uses the actual class-reader opening and
    does not require a generated recursor rule to exist. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenSyntaxFacts OpenTyping FlatPosMono U4Slots FlatBlockAccess FlatRecordedData ClassCtorFacts
  TelescopeRecursiveCalls RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths RecursivePathCount
  RestoredCtorReading CheckedRecursivePaths.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedSlotCounts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading.
Theorem count:forall ops env p tys rd ms c ca x table ctx d j cls tele nf domains leaf member ids,
  classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->
  In(FlatRecordedData.record ctx ca d)table->length(FlatBlockAccessibility.datumNormals d)=snd ca->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->
  nth_error(ctorKinds x)j=Some(FieldRecursive cls tele)->nth_error(FlatBlockAccessibility.datumNormals d)j=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+j)nf domains leaf member->member<length(ctxNames ctx)->tele=length domains.
Proof.
  intros ops env p tys rd ms c ca x table ctx d j cls tele nf domains leaf member ids
    hc hsub hu hin hlen hfields hleaf hparams hk hn hp hmember.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hc)as[e0[pos[ihs[vs[rest[ks[tyd hread]]]]]]].
  destruct hread as[he0[hname[hminor[ho[hks[hagree[hdecl hx]]]]]]].
  assert(heq:e0=FlatRecordedData.record ctx ca d).
  { apply(ClassCtorFacts.names_injective table hu e0(FlatRecordedData.record ctx ca d)(hsub e0 he0)hin);exact hname. }
  rewrite heq in ho.
  assert(hkind:nth_error ks j=Some(FieldRecursive cls tele))by(rewrite hx in hk;exact hk).
  destruct(CheckedRecursivePaths.classFieldsOf_recursive_row p ihs 0 vs ks hks j cls tele hkind)as[fv[hfv htele]].
  assert(hclosed:ClosedImages(nestHoleImg ctx[])).
  { intros i e hi;eapply RestoredCtorReading.hole_images_closed;[exact hparams|exact hi]. }
  assert(hopen:openPisAtFvars(length(FlatBlockAccessibility.datumNormals d))
    (replaceFVars(nestHoleImg ctx[])(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)))
    (InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(vs,rest))by(rewrite hlen;exact ho).
  destruct(RestoredFieldPaths.open_field _ _ _ _ _ _ _ hfields hleaf hclosed hopen j nf hn)as[fv'[hfv' hty]].
  rewrite hfv in hfv';inversion hfv';subst fv'.
  assert(himages:ClosedImages(imagesAfter(nestHoleImg ctx[])(hiAt ctx 0)(firstn j vs))).
  { apply RestoredFieldPaths.imagesAfter_closed;[exact hclosed|apply RestoredFieldPaths.forall_firstn;
      apply(RestoredFieldPaths.openers_closed(InductiveBlocks.bs_nP p+InductiveBlocks.blockK p));
      eapply RestoredTelescopeReading.openPisAtFvars_openers;exact hopen]. }
  rewrite htele,hty;apply(RecursivePathCount.restored_path_count ctx ids(hiAt ctx 0+j)nf domains leaf member hp
    ltac:(unfold hiAt;lia)(imagesAfter(nestHoleImg ctx[])(hiAt ctx 0)(firstn j vs))0
    (nth member(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx)himages).
  rewrite RecursivePathCount.imagesAfter_below by(unfold hiAt;lia);exact(CheckedRecursivePaths.root_image ctx member hmember).
Qed.
End CheckedSlotCounts.
Print Assumptions CheckedSlotCounts.count.
