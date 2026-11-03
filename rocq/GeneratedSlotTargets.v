(** The class selected by each generated IH names the same mutual member
    as its retained positivity slot. Bounds and name mapping are the
    source-reader invariants; class and member positions need not agree. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenSyntaxFacts OpenTyping FlatPosMono U4Slots FlatBlockAccess FlatRecordedData RecursiveMinor
  ParameterReading ConstructorBatchFacts ClassReadBounds ClassFieldBounds ClassFieldFacts ClassCtorFacts ClassMemberTargets
  RestoredCtorReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RecursivePathCount
  RestoredFieldPaths CheckedRecursivePaths.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedSlotTargets.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Lemma instantiate_const_head:forall e d ty k name us,
  getAppFn(instantiate1 e(EFVar d ty)k)=EConst name us->getAppFn e=EConst name us.
Proof.
  induction e;intros d ty k name us hh;cbn[instantiate1 getAppFn]in *;try exact hh;try discriminate.
  - destruct(n=?k);try discriminate;destruct(k <? n);discriminate.
  - exact(IHe1 d ty k name us hh).
Qed.
Theorem open_const_head:forall n e doms leaf d vs opened,
  InductiveBlocks.stripPis n e=Some(doms,leaf)->openPisAtFvars n e d=Some(vs,opened)->
  forall name us,getAppFn opened=EConst name us->getAppFn leaf=EConst name us.
Proof.
  induction n;intros e doms leaf d vs opened hs ho name us hh;cbn[InductiveBlocks.stripPis openPisAtFvars]in hs,ho.
  - inversion hs;inversion ho;subst;exact hh.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[ads last]|]eqn:ht;try discriminate.
    inversion hs;subst doms last.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[xs rest]|]eqn:hr;try discriminate;inversion ho;subst vs opened.
    destruct(ParameterTelescopeReading.stripPis_instantiate1 n e2 ads leaf ht(EFVar d e1)0)as[ds hd].
    cbn[Nat.add]in hd;pose proof(IHn _ _ _ _ _ _ hd hr name us hh)as hc.
    eapply instantiate_const_head;exact hc.
Qed.
Theorem checked_target:forall ops env p tys rd ms c ca x table ctx d ids j cls tele s,
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->ClassMemberTargets.NameMap p ms->
  Forall(ClassReadBounds.SlotBound(length ms))(readSlots rd)->
  classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  length(FlatBlockAccessibility.datumNormals d)=snd ca->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->nth_error(ctorKinds x)j=Some(FieldRecursive cls tele)->
  RecursiveMinor.slotIndex s=j->RecursiveMinor.SlotOk ctx ids d s->RecursiveMinor.slotTarget s<length(ctxNames ctx)->
  majorMember(nth cls ms defaultMajor)=Some(RecursiveMinor.slotTarget s).
Proof.
  intros ops env p tys rd ms c ca x table ctx d ids j cls tele s hnames huniq hmap hslots hc hsub hu hin hlen hfields hleaf hparams hj hi hs ht.
  destruct(ClassFieldBounds.classCtorOf_bounds _ _ _ _ _ _ _ _ _ hslots hc)as[hcb[hkslen hksbound]].
  rewrite Forall_forall in hksbound;specialize(hksbound _ (nth_error_In _ _ hj)).
  assert(hcls:nth_error ms cls=Some(nth cls ms defaultMajor))by(apply nth_error_nth';exact hksbound).
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hc)as[e0[pos[ihs[oldvs[oldrest[ks[tyd hread]]]]]]].
  destruct hread as[he0[hname[hminor[hold[hks[hagree[hdecl hx]]]]]]].
  assert(heq:e0=FlatRecordedData.record ctx ca d).
  { apply(ClassCtorFacts.names_injective table hu e0(FlatRecordedData.record ctx ca d)(hsub e0 he0)hin);exact hname. }
  rewrite heq in hold;rewrite hx in hj.
  destruct(CheckedRecursivePaths.classFieldsOf_recursive_row p ihs 0 oldvs ks hks j cls tele hj)as[fv[hfv htele]].
  destruct(ClassFieldFacts.classFieldsAgree_rows _ _ _ _ _ _ _ _ _ hagree j cls tele hj)as[doms[checkleaf[hstrip[hclass hnodes]]]].
  rewrite Nat.add_0_l,(nth_error_nth _ _ defaultExpr hfv)in hstrip.
  destruct hs as[hkind[hkt[hn hp]]];rewrite hi in hn,hp.
  assert(hclosed:ClosedImages(nestHoleImg ctx[])).
  { intros i e he;eapply RestoredCtorReading.hole_images_closed;[exact hparams|exact he]. }
  assert(hold':openPisAtFvars(length(FlatBlockAccessibility.datumNormals d))
    (replaceFVars(nestHoleImg ctx[])(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)))
    (InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(oldvs,oldrest))by(rewrite hlen;exact hold).
  destruct(RestoredFieldPaths.open_field _ _ _ _ _ _ _ hfields hleaf hclosed hold' j(RecursiveMinor.slotNormal s)hn)as[fv'[hfv' hty]].
  rewrite hfv in hfv';inversion hfv';subst fv'.
  set(image:=imagesAfter(nestHoleImg ctx[])(hiAt ctx 0)(firstn j oldvs)).
  assert(himage:ClosedImages image).
  { apply RestoredFieldPaths.imagesAfter_closed;[exact hclosed|apply RestoredFieldPaths.forall_firstn;
      apply(RestoredFieldPaths.openers_closed(InductiveBlocks.bs_nP p+InductiveBlocks.blockK p));eapply openPisAtFvars_openers;exact hold]. }
  assert(hroot:ctxNumParams ctx+RecursiveMinor.slotTarget s<hiAt ctx 0)by(unfold hiAt;lia).
  assert(hrootimage:image(ctxNumParams ctx+RecursiveMinor.slotTarget s)=
    Some(mkAppN(EConst(nth(RecursiveMinor.slotTarget s)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx)))(ctxParams ctx))).
  { unfold image;rewrite RecursivePathCount.imagesAfter_below by exact hroot;apply CheckedRecursivePaths.root_image;exact ht. }
  assert(hcount:tele=length(RecursiveMinor.slotDomains s)).
  { rewrite htele,hty;apply(RecursivePathCount.restored_path_count ctx ids(hiAt ctx 0+j)(RecursiveMinor.slotNormal s)
      (RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(RecursiveMinor.slotTarget s)hp ltac:(lia)image 0
      (nth(RecursiveMinor.slotTarget s)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx)himage hrootimage). }
  pose proof(leafPath_open ctx ids(hiAt ctx 0+j)(RecursiveMinor.slotNormal s)(RecursiveMinor.slotDomains s)
    (RecursiveMinor.slotLeaf s)(RecursiveMinor.slotTarget s)hp image 0 himage)as hopen.
  destruct hp as[_[_[[ty hh]hrest]]].
  assert(hhead:getAppFn(replaceFVars(imagesAfter image(hiAt ctx 0+j)(restoredVars image(hiAt ctx 0+j)0(RecursiveMinor.slotDomains s)))
    (RecursiveMinor.slotLeaf s))=EConst(nth(RecursiveMinor.slotTarget s)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))).
  { eapply RecursivePathCount.replaced_member_head;[exact hh|rewrite RecursivePathCount.imagesAfter_below by lia;exact hrootimage]. }
  rewrite hty,hcount in hstrip.
  pose proof(open_const_head _ _ _ _ _ _ _ hstrip hopen _ _ hhead)as hcheckedhead.
  unfold classLeafAt in hclass;rewrite hcheckedhead in hclass;apply Name_eqb_eq in hclass.
  rewrite <-(hmap cls _ hcls),<-hclass,<-hnames;apply ConstructorBatchFacts.findNameIdx_nth;assumption.
Qed.
End GeneratedSlotTargets.
Print Assumptions GeneratedSlotTargets.checked_target.
