(** Every recursive field selected by the class checker has a retained
    Recursive/Reflexive positivity derivation and a constructed LFP slot.
    Ordinary fields are excluded by their actual no-occurrence check. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono
  U4Slots FieldWalkFacts FieldInvariants FieldPrefixTyping FlatFieldTelescope TelescopeRecursiveCalls RecursiveMinor
  FlatBlockAccess CtorDataExtraction FlatRecordedData ClassCtorFacts RestoredTelescopeSyntax RestoredTelescopeReading
  RestoredFieldPaths RestoredCtorReading OrdinaryRestoration.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedSlotKinds.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono.
Theorem classFieldsOf_recursive_occ:forall p ihs off fvs ks,
  classFieldsOf p ihs off fvs=ret ks->forall j c tele,nth_error ks j=Some(FieldRecursive c tele)->
  exists fv,nth_error fvs j=Some fv /\ nestOcc(InductiveBlocks.memberNames p)0 0(fvarTypeD fv)=true.
Proof.
  intros p ihs off fvs;revert off;induction fvs as[|fv fvs ih];intros off ks hr j c tele hj;cbn[classFieldsOf]in hr.
  - inversion hr;subst;destruct j;discriminate.
  - apply bind_ok in hr as[k[hk hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst ks.
    destruct j as[|j];cbn[nth_error]in hj.
    + inversion hj;subst k.
      destruct(nestOcc(InductiveBlocks.memberNames p)0 0(fvarTypeD fv))eqn:ho;
        destruct(filter(fun q=>fst q=?off)ihs)as[|[idx t]matches];try discriminate;
        destruct matches;try discriminate;exists fv;split;[reflexivity|exact ho].
    + destruct(ih(S off)rest hrest j c tele hj)as[f[hf ht]];exists f;split;assumption.
Qed.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ids:nat->list Expr).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem checked_slot:forall p tys rd ms c ca x table holes out d j cls tele,
  ctxNames ctx=InductiveBlocks.memberNames p->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  nth_error(ctorKinds x)j=Some(FieldRecursive cls tele)->
  exists s,RecursiveMinor.slotIndex s=j /\ RecursiveMinor.SlotOk ctx ids d s /\ RecursiveMinor.slotTarget s<length(ctxNames ctx).
Proof.
  intros p tys rd ms c ca x table holes out d j cls tele hnames[[hdr hguards][hncount hmatch]]hcrest hparams hc hsub hu hin hj.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hdr hcrest)
    as[has[hfs hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hc)as[e0[pos[ihs[oldvs[oldrest[ks[tyd hread]]]]]]].
  destruct hread as[he0[hname[hminor[hold[hks[hagree[hdecl hx]]]]]]].
  assert(heq:e0=FlatRecordedData.record ctx ca d).
  { apply(ClassCtorFacts.names_injective table hu e0(FlatRecordedData.record ctx ca d)(hsub e0 he0)hin);exact hname. }
  rewrite heq in hold;rewrite hx in hj.
  destruct(classFieldsOf_recursive_occ p ihs 0 oldvs ks hks j cls tele hj)as[fv[hfv hocc]].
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
  - pose proof(ConstructorFieldInvariants.fieldsScoped_nth _ _ j a has ha)as hsa.
    destruct(FlatFieldTelescope.checked_path C M H cval env phi ops ctx whnf_reading _ _ _ _ _ hflat hsa member ids htarget former_arity)
      as[hm[ds[leaf[ty[hp[hs[hh[hguard harity]]]]]]]].
    exists(RecursiveMinor.mkSlot j kind member nf ds leaf);split;[reflexivity|split;[|exact hm]].
    split;[exact hk|split;[exact htarget|split;[exact hnf|]]].
    split;[exact hp|split;[exact hs|split;[exists ty;exact hh|auto]]].
Qed.
End Checked.
End GeneratedSlotKinds.
Print Assumptions GeneratedSlotKinds.checked_slot.
