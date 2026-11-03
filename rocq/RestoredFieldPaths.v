(** Exact field substitution and recursive IH path correspondence across
    the class check's normal-form opening and the later rule generator.
    Old and new field depths are independent. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping
  FlatPosMono U4Slots TelescopeRecursiveCalls RestoredTelescopeSyntax RestoredTelescopeReading
  RestoredRecursivePath RecursivePathCount.
Import ListNotations.
Unset Implicit Arguments.
Module RestoredFieldPaths.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Lemma forall_firstn:forall A(P:A->Prop)xs,Forall P xs->forall n,Forall P(firstn n xs).
Proof. intros A P xs hp;induction hp;intros[|n];cbn[firstn];constructor;auto. Qed.
Theorem openers_closed:forall dt xs,Openers dt xs->Forall(fun x=>bvarBound x=0)xs.
Proof.
  intros dt xs;revert dt;induction xs as[|x xs ih];intros dt hx;[constructor|].
  destruct hx as[[ty ->]hx];constructor;[reflexivity|exact(ih(S dt)hx)].
Qed.
Theorem imagesAfter_closed:forall xs f ds,ClosedImages f->Forall(fun x=>bvarBound x=0)xs->ClosedImages(imagesAfter f ds xs).
Proof.
  induction xs as[|x xs ih];intros f ds hf hx;[exact hf|inversion hx;subst;cbn[imagesAfter];apply ih;[apply update_closed;assumption|assumption]].
Qed.
Theorem vars_annotations:forall fs f ds dt,map fvarTypeD(restoredVars f ds dt fs)=openedDomains f ds fs(restoredVars f ds dt fs).
Proof. induction fs;intros f ds dt;[reflexivity|cbn[restoredVars map fvarTypeD openedDomains];f_equal;apply IHfs]. Qed.
Theorem open_annotations:forall fs ds dt leaf f vs rest,
  ConstructorU4Slots.FieldsScoped ds fs->Scoped(ds+length fs)leaf->ClosedImages f->
  openPisAtFvars(length fs)(replaceFVars f(closeTelescope fs ds leaf))dt=Some(vs,rest)->
  map fvarTypeD vs=openedDomains f ds fs vs.
Proof.
  intros fs ds dt leaf f vs rest hfs hl hc ho;rewrite(restored_open fs ds dt leaf f hfs hl hc)in ho;inversion ho;subst;apply vars_annotations.
Qed.
Theorem open_field:forall fs ds dt leaf f vs rest,
  ConstructorU4Slots.FieldsScoped ds fs->Scoped(ds+length fs)leaf->ClosedImages f->
  openPisAtFvars(length fs)(replaceFVars f(closeTelescope fs ds leaf))dt=Some(vs,rest)->forall j nf,
  nth_error fs j=Some nf->exists fv,nth_error vs j=Some fv /\
    fvarTypeD fv=replaceFVars(imagesAfter f ds(firstn j vs))nf.
Proof.
  intros fs ds dt leaf f vs rest hfs hl hc ho j nf hn.
  pose proof(open_annotations fs ds dt leaf f vs rest hfs hl hc ho)as he.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hlen.
  pose proof(openedDomains_nth fs ds f vs hlen j nf hn)as hf;rewrite <-he,nth_error_map in hf.
  destruct(nth_error vs j)as[fv|]eqn:hv;[exists fv;split;[reflexivity|inversion hf;reflexivity]|discriminate].
Qed.
Theorem generated_field_path:forall fs ds oldDepth newDepth leaf f oldvs oldrest newvs ws j nf ctx ids recDs recLeaf t,
  ConstructorU4Slots.FieldsScoped ds fs->Scoped(ds+length fs)leaf->ClosedImages f->
  openPisAtFvars(length fs)(replaceFVars f(closeTelescope fs ds leaf))oldDepth=Some(oldvs,oldrest)->
  length newvs=length fs->Openers newDepth newvs->
  targetPiDomsWith newvs(replaceFVars f(closeTelescope fs ds leaf))=Some ws->nth_error fs j=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(ds+j)nf recDs recLeaf t->ctxNumParams ctx+t<ds->
  forall name us ps,f(ctxNumParams ctx+t)=Some(mkAppN(EConst name us)ps)->
  forall fv tele,nth_error oldvs j=Some fv->tele=RecursivePathCount.count(fvarTypeD fv)->
  forall g cls endDepth,
  tele=length recDs /\ exists w,nth_error ws j=Some w /\
  let newImage:=imagesAfter f ds(firstn j newvs)in
  let ihvs:=restoredVars newImage(ds+j)endDepth recDs in
  ihParts g cls tele w endDepth=Some(ihvs,
    skipn(majorNumParams(nth cls(genClasses g)defaultMajor))(getAppArgs(replaceFVars(imagesAfter newImage(ds+j)ihvs)recLeaf))).
Proof.
  intros fs ds oldDepth newDepth leaf f oldvs oldrest newvs ws j nf ctx ids recDs recLeaf t
    hfs hl hc ho hnew hvnew hw hn hp hroot name us ps hmap fv tele hfv htele g cls endDepth.
  destruct(open_field fs ds oldDepth leaf f oldvs oldrest hfs hl hc ho j nf hn)as[fv'[hfv' hty]].
  rewrite hfv in hfv';inversion hfv';subst fv'.
  assert(hcold:ClosedImages(imagesAfter f ds(firstn j oldvs))).
  { apply imagesAfter_closed;[exact hc|apply forall_firstn;apply(openers_closed oldDepth);eapply openPisAtFvars_openers;exact ho]. }
  assert(hcnew:ClosedImages(imagesAfter f ds(firstn j newvs))).
  { apply imagesAfter_closed;[exact hc|apply forall_firstn;exact(openers_closed newDepth newvs hvnew)]. }
  assert(hlen:tele=length recDs).
  { rewrite htele,hty;apply(RecursivePathCount.restored_path_count ctx ids(ds+j)nf recDs recLeaf t hp ltac:(lia)
      (imagesAfter f ds(firstn j oldvs))endDepth name us ps hcold).
    rewrite RecursivePathCount.imagesAfter_below by exact hroot;exact hmap. }
  split;[exact hlen|].
  rewrite(targetPiDomsWith_restored fs ds leaf f newvs hfs hl hc hnew(openers_closed newDepth newvs hvnew))in hw;
    inversion hw;subst ws.
  exists(replaceFVars(imagesAfter f ds(firstn j newvs))nf);split;[exact(openedDomains_nth fs ds f newvs hnew j nf hn)|].
  rewrite hlen;exact(ihParts_path ctx ids(ds+j)nf recDs recLeaf t hp(imagesAfter f ds(firstn j newvs))endDepth g cls hcnew).
Qed.
End RestoredFieldPaths.
Print Assumptions RestoredFieldPaths.generated_field_path.
