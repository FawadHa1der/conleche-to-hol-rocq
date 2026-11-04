(** Positivity remains checked in the former environment while class
    constructor metadata is read after constructor installation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono
  U4Slots FieldWalkFacts FieldInvariants FieldPrefixTyping FlatFieldTelescope TelescopeRecursiveCalls RecursiveMinor
  FlatBlockAccess CtorDataExtraction FlatRecordedData ClassCtorFacts RestoredTelescopeSyntax RestoredTelescopeReading
  RestoredFieldPaths RestoredCtorReading OrdinaryRestoration GeneratedSlotKinds SourceFieldInvariants SourceFrame SourceFieldPath.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGrowingSlots.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono.
Section Checked.
Variables(env:Env)(ops:CheckerOps)(ctx:NestCtx)(ids:nat->list Expr).
Hypothesis normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem checked_slot:forall classenv p tys rd ms c ca x table holes out d j cls tele,
  ctxNames ctx=InductiveBlocks.memberNames p->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops classenv p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  nth_error(ctorKinds x)j=Some(FieldRecursive cls tele)->
  exists s,RecursiveMinor.slotIndex s=j /\ RecursiveMinor.SlotOk ctx ids d s /\ RecursiveMinor.slotTarget s<length(ctxNames ctx).
Proof.
  intros classenv p tys rd ms c ca x table holes out d j cls tele hnames[[hdr hguards][hncount hmatch]]hcrest hparams hc hsub hu hin hj.
  destruct(SourceFieldInvariants.fields_scoped ops env normal_frame ctx[] _ _ _ _ _ _ _ hdr hcrest)
    as[has[hfs hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hc)as[e0[pos[ihs[oldvs[oldrest[ks[tyd hread]]]]]]].
  destruct hread as[he0[hname[hminor[hold[hks[hagree[hdecl hx]]]]]]].
  assert(heq:e0=FlatRecordedData.record ctx ca d).
  { apply(ClassCtorFacts.names_injective table hu e0(FlatRecordedData.record ctx ca d)(hsub e0 he0)hin);exact hname. }
  rewrite heq in hold;rewrite hx in hj.
  destruct(GeneratedSlotKinds.classFieldsOf_recursive_occ p ihs 0 oldvs ks hks j cls tele hj)as[fv[hfv hocc]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ hold))as hvslen.
  assert(hjbound:j<length(FlatBlockAccessibility.datumNormals d)).
  { assert(j<length oldvs)by(apply nth_error_Some;rewrite hfv;discriminate);lia. }
  set(nf:=nth j(FlatBlockAccessibility.datumNormals d)(EBVar 0)).
  assert(hnf:nth_error(FlatBlockAccessibility.datumNormals d)j=Some nf)by(apply nth_error_nth';exact hjbound).
  destruct(ConstructorFieldPrefixTyping.normal_indexed ops env ctx[]_ _ _ _ _ _ _ hdr j nf hnf)as[a[kind[ha[hk hflat]]]].
  assert(hclosed:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx[])).
  { intros i e hi;cbn[nestHoleImg]in hi;destruct((ctxNumParams ctx<=?i)&&(i <? hiAt ctx 0));[|discriminate].
    inversion hi;subst;eapply RestoredCtorReading.apps_bvar_closed;[reflexivity|exact hparams]. }
  assert(hold':openPisAtFvars(length(FlatBlockAccessibility.datumNormals d))
    (replaceFVars(nestHoleImg ctx[])(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)))
    (InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(oldvs,oldrest))by(rewrite hlen,hncount;exact hold).
  destruct(RestoredFieldPaths.open_field _ _ _ _ _ _ _ hfs ltac:(rewrite hlen;exact hleaf)hclosed hold' j nf hnf)as[fv'[hfv' he]].
  rewrite hfv in hfv';inversion hfv';subst fv';rewrite he,<-hnames in hocc.
  destruct(OrdinaryRestoration.flat_kind_cases _ _ _ _ _ _ _ _ _ hflat)as[hord|[member htarget]].
  - subst kind;pose proof(OrdinaryRestoration.ordinary_field _ _ _ _ _ _ hflat
      (InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)oldvs j(RestoredTelescopeReading.openPisAtFvars_openers _ _ _ _ _ hold))as hn;congruence.
  - pose proof(SourceFieldInvariants.frames_nth _ _ j a
      (proj1(SourceFieldInvariants.fields_frames ops env normal_frame ctx[]_ _ _ _ _ _ _ hdr hcrest))ha)as hsa.
    destruct(SourceFieldPath.checked ops env ctx normal_frame _ _ _ _ _ hflat hsa member ids htarget former_arity)
      as[hm[ds[leaf[ty[hp[hs[hh[hguard harity]]]]]]]].
    exists(RecursiveMinor.mkSlot j kind member nf ds leaf);split;[reflexivity|split;[|exact hm]].
    split;[exact hk|split;[exact htarget|split;[exact hnf|]]].
    split;[exact hp|split;[exact hs|split;[exists ty;exact hh|auto]]].
Qed.
End Checked.
End SourceGrowingSlots.
Print Assumptions SourceGrowingSlots.checked_slot.
