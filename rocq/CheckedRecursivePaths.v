(** Accepted constructor field metadata determines the exact IH path used
    in classGenRule. The old class-reader opening and the new rule opening
    are recovered from their runs; the field count comes from classFieldsOf. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenSyntaxFacts OpenTyping FlatPosMono U4Slots FlatBlockAccess FlatRecordedData ClassCtorFacts
  TelescopeRecursiveCalls RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RecursivePathCount
  RestoredFieldPaths GeneratedLambdaReading RestoredCtorReading.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedRecursivePaths.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Theorem classFieldsOf_recursive_row:forall p ihs off fvs ks,
  classFieldsOf p ihs off fvs=ret ks->forall j c tele,nth_error ks j=Some(FieldRecursive c tele)->
  exists fv,nth_error fvs j=Some fv /\ tele=RecursivePathCount.count(fvarTypeD fv).
Proof.
  intros p ihs off fvs;revert off;induction fvs as[|fv fvs ih];intros off ks hr j c tele hj;cbn[classFieldsOf]in hr.
  - inversion hr;subst;destruct j;discriminate.
  - apply bind_ok in hr as[k[hk hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst ks.
    destruct j as[|j];cbn[nth_error]in hj.
    + inversion hj;subst k.
      destruct(nestOcc(InductiveBlocks.memberNames p)0 0(fvarTypeD fv));
        destruct(filter(fun q=>fst q=?off)ihs)as[|[idx t]matches];try discriminate;
        destruct matches;try discriminate;inversion hk;subst tele;exists fv;split;reflexivity.
    + destruct(ih(S off)rest hrest j c tele hj)as[f[hf ht]];exists f;split;assumption.
Qed.
Lemma root_image:forall ctx t,t<length(ctxNames ctx)->nestHoleImg ctx[](ctxNumParams ctx+t)=
  Some(mkAppN(EConst(nth t(ctxNames ctx)NAnon)(map LParam(ctxLps ctx)))(ctxParams ctx)).
Proof.
  intros ctx t ht;cbn[nestHoleImg].
  assert(hlo:(ctxNumParams ctx<=?ctxNumParams ctx+t)=true)by(apply Nat.leb_le;lia).
  assert(hhi:(ctxNumParams ctx+t <? hiAt ctx 0)=true)by(apply Nat.ltb_lt;unfold hiAt;lia).
  rewrite hlo,hhi;cbn[andb];replace(ctxNumParams ctx+t-ctxNumParams ctx)with t by lia;reflexivity.
Qed.
Theorem checked_generated_path:forall ops env p tys rd ms c ca x table ctx d g recOf rlvls rhs j cls tele nf recDs recLeaf member ids,
  classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->
  In(FlatRecordedData.record ctx ca d)table->
  length(FlatBlockAccessibility.datumNormals d)=snd ca->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->
  nth_error(ctorKinds x)j=Some(FieldRecursive cls tele)->nth_error(FlatBlockAccessibility.datumNormals d)j=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+j)nf recDs recLeaf member->member<length(ctxNames ctx)->
  classGenRule g recOf rlvls c x=Some rhs->
  tele=length recDs /\ exists fvs tail ws,
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,tail) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\
    let image:=imagesAfter(nestHoleImg ctx[])(hiAt ctx 0)(firstn j fvs)in
    let endDepth:=length(genPrefix g)+ctorNumFields x in
    let ihvs:=restoredVars image(hiAt ctx 0+j)endDepth recDs in
    ihParts g cls tele(nth j ws defaultExpr)endDepth=Some(ihvs,
      skipn(majorNumParams(nth cls(genClasses g)defaultMajor))(getAppArgs(replaceFVars(imagesAfter image(hiAt ctx 0+j)ihvs)recLeaf))).
Proof.
  intros ops env p tys rd ms c ca x table ctx d g recOf rlvls rhs j cls tele nf recDs recLeaf member ids
    hc hsub hu hin hlen hfields hleaf hparams hk hn hp hmember hg.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hc)as[e0[pos[ihs[oldvs[oldrest[ks[tyd hread]]]]]]].
  destruct hread as[he0[hname[hminor[hold[hks[hagree[hdecl hx]]]]]]].
  assert(heq:e0=FlatRecordedData.record ctx ca d).
  { apply(ClassCtorFacts.names_injective table hu e0(FlatRecordedData.record ctx ca d)(hsub e0 he0)hin);exact hname. }
  rewrite heq in hold.
  assert(hnfields:ctorNumFields x=snd ca)by(rewrite hx;reflexivity).
  assert(hwalk:ctorWalked x=nfType(FlatRecordedData.record ctx ca d))by(rewrite hx,heq;reflexivity).
  assert(hkind:nth_error ks j=Some(FieldRecursive cls tele))by(rewrite hx in hk;exact hk).
  destruct(classFieldsOf_recursive_row p ihs 0 oldvs ks hks j cls tele hkind)as[fv[hfv htele]].
  destruct(GeneratedLambdaReading.generated_parts _ _ _ _ _ _ hg)as[tail[fvs[ws[ihlist[hopen[hws hgen]]]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ hopen))as hfvs;rewrite hnfields,<-hlen in hfvs.
  pose proof(openPisAtFvars_openers _ _ _ _ _ hopen)as hopeners.
  assert(hclosed:ClosedImages(nestHoleImg ctx[])).
  { intros i e hi;eapply RestoredCtorReading.hole_images_closed;[exact hparams|exact hi]. }
  assert(hold':openPisAtFvars(length(FlatBlockAccessibility.datumNormals d))
    (replaceFVars(nestHoleImg ctx[])(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)))
    (InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(oldvs,oldrest))by(rewrite hlen;exact hold).
  assert(hws':targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx[])
    (closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)))=Some ws)by(rewrite hwalk in hws;exact hws).
  destruct(RestoredFieldPaths.generated_field_path(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)
    (InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)(length(genPrefix g))(FlatBlockAccessibility.datumResult d)
    (nestHoleImg ctx[])oldvs oldrest fvs ws j nf ctx ids recDs recLeaf member
    hfields hleaf hclosed hold' hfvs hopeners hws' hn hp ltac:(unfold hiAt;lia)
    (nth member(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx)(root_image ctx member hmember)
    fv tele hfv htele g cls(length(genPrefix g)+ctorNumFields x))as[ht[w[hw hih]]].
  split;[exact ht|exists fvs,tail,ws;split;[exact hopen|split;[exact hws|]]].
  rewrite(nth_error_nth _ _ defaultExpr hw);exact hih.
Qed.
End CheckedRecursivePaths.
Print Assumptions CheckedRecursivePaths.checked_generated_path.
