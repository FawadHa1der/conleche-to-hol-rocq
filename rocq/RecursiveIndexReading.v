(** The indices computed by ihParts are the retained recursive leaf's
    original indices. Restored former parameters are removed exactly once;
    every remaining index is read through the derived image-frame law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono HoleMono ReplacementSpines CrestReturnFacts FreeReplacementReading TelescopeRecursiveCalls
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RecursivePathCount RestoredFieldPaths RecursiveImageFrames.
Import ListNotations.
Unset Implicit Arguments.
Module RecursiveIndexReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Lemma args_scoped:forall e ds,Scoped ds e->forall a,In a(getAppArgs e)->Scoped ds a.
Proof.
  induction e;intros ds hs a ha;cbn[getAppArgs]in ha;try contradiction.
  apply in_app_iff in ha as[ha|ha].
  - apply(IHe1 ds);[destruct hs;split;cbn[fvarRange bvarBound]in *;lia|exact ha].
  - destruct ha as[<-|[]];destruct hs;split;cbn[fvarRange bvarBound]in *;lia.
Qed.
Lemma restored_indices:forall leaf i ty f name us params,
  getAppFn leaf=EFVar i ty->f i=Some(mkAppN(EConst name us)params)->
  skipn(length params)(getAppArgs(replaceFVars f leaf))=map(replaceFVars f)(getAppArgs leaf).
Proof.
  intros leaf i ty f name us params hh hf.
  rewrite <-(mkAppN_getApp leaf)at 1;rewrite CrestReturnFacts.replaceFVars_apps,hh;cbn[replaceFVars];rewrite hf.
  rewrite !ReplacementSpines.getAppArgs_apps;cbn[getAppArgs List.app].
  rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem restored_indices_read:forall leaf ds dt source target f i ty name us params,
  Scoped ds leaf->ClosedImages f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  getAppFn leaf=EFVar i ty->f i=Some(mkAppN(EConst name us)params)->
  map(fun a=>interp cval env phi target(readAt dt a))(skipn(length params)(getAppArgs(replaceFVars f leaf)))=
  map(fun a=>interp cval env phi source(readAt ds a))(getAppArgs leaf).
Proof.
  intros leaf ds dt source target f i ty name us params hs hc hl hh hf.
  rewrite(restored_indices leaf i ty f name us params hh hf),map_map;apply map_ext_in;intros a ha.
  destruct(args_scoped leaf ds hs a ha)as[haf hab];apply FreeVariableReplacementReading.replaceFVars_readAt;assumption.
Qed.
Theorem ih_indices_read:forall ctx ids ds nf fields leaf member,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fields leaf member->ctxNumParams ctx+member<ds->
  forall f dt source target name us params,
  ClosedImages f->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  f(ctxNumParams ctx+member)=Some(mkAppN(EConst name us)params)->forall ys,length ys=length fields->
  let vs:=restoredVars f ds dt fields in
  let opened:=replaceFVars(imagesAfter f ds vs)leaf in
  map(fun a=>interp cval env phi(HoleMonotonicity.consList ys target)(readAt(dt+length fields)a))
    (skipn(length params)(getAppArgs opened))=
  map(fun a=>interp cval env phi(HoleMonotonicity.consList ys source)(readAt(ds+length fields)a))(getAppArgs leaf).
Proof.
  intros ctx ids ds nf fields leaf member hp hroot f dt source target name us params hc hs hl hf ys hy.
  pose proof(leafPath_open _ _ _ _ _ _ _ hp f dt hc)as hopen.
  pose proof(openPisAtFvars_openers _ _ _ _ _ hopen)as hv.
  pose proof(restoredVars_length fields f ds dt)as hlen.
  destruct(RecursiveImageFrames.imagesAfter_laws cval env phi(restoredVars f ds dt fields)ds dt f source target hv hs hl ys ltac:(lia))as[hs' hl'].
  rewrite hlen in hl'.
  destruct hp as[_[hleaf[[ty hh]hrest]]].
  apply(restored_indices_read leaf(ds+length fields)(dt+length fields)
    (HoleMonotonicity.consList ys source)(HoleMonotonicity.consList ys target)(imagesAfter f ds(restoredVars f ds dt fields))
    (ctxNumParams ctx+member)ty name us params hleaf).
  - apply RestoredFieldPaths.imagesAfter_closed;[exact hc|exact(RestoredFieldPaths.openers_closed dt _ hv)].
  - exact hl'.
  - exact hh.
  - rewrite RecursivePathCount.imagesAfter_below by exact hroot;exact hf.
Qed.
End Reading.
End RecursiveIndexReading.
Print Assumptions RecursiveIndexReading.ih_indices_read.
