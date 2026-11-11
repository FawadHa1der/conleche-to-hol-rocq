(** The executed nested telescope's result arguments are the stored
    canonical index readings at the exact substituted parameter/hole
    frame, under the identical field payload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts BlockInstall BlockPositivity
  OpenTyping SourceFrame HoleMono ParameterReading FreeReplacementReading NestedPosDeriv NestedTailSyntax NestedFrameCrest
  NestedGroupSubstitution NestedGroupValuation NestedSubstitutionReading NestedTelescopeSubstitution
  NestedFrameFields NestedResultSyntax NestedResultReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrameResult.
Import BlockInstallation BlockPositivity OpenTyping.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Hypothesis congruent:forall n psi psi',(forall p,psi p=psi' p)->cval n psi=cval n psi'.
Theorem result:forall ops ctx prog hi names grp lps us ds raw canon fields c nf indices crest kinds normal res ts,
  NoDup lps->length us=length lps->
  (forall n,In n(map fst grp)<->In n names)->c<length names->
  Forall(SourceFrame.Frame hi)ds->hasFvar raw=false->bvarBound raw=0->
  nestCanonCrest names(map LParam lps)(length ds)raw=Some canon->nestOcc names 0 0 canon=false->
  readAt(length ds+length names)canon=InductiveBlocks.mkPis fields(mkAppN(EBVar(nf+(length names-1-c)))indices)->
  length fields=nf->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles hi grp)(instantiateLevels lps us raw)=Some crest->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele prog(hi+length grp)nf 0 crest kinds normal res)ts->
  SourceFrame.Frame(hi+length grp)crest->forall target base xs,length xs=nf->
  map(fun e=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(hi+length grp+nf)e))(getAppArgs res)=
  map(interp cval env(UniverseCompare.substFn phi lps us)
    (HoleMonotonicity.consList xs(NestedFrameFields.sourceFrame cval env phi ds
      (NestedGroupSubstitution.reorder names(map fst grp)(NestedPositivity.grpHoles hi grp))(hi+length grp)target base)))indices.
Proof.
  intros ops ctx prog hi names grp lps us ds raw canon fields c nf indices crest kinds normal res ts
    unique levels members selected frames closed bounded canonical free reading count run deriv framed target base xs size.
  destruct(NestedSubstitutionReading.canonical_scope _ _ _ _ _ closed bounded canonical)as[range bound].
  destruct(NestedTelescopeSubstitution.canonical_fields _ _ _ _ reading)as[rawfields[tail[strip[fields_read leaf]]]].
  rewrite count in strip,leaf.
  set(images:=NestedGroupSubstitution.reorder names(map fst grp)(NestedPositivity.grpHoles hi grp)).
  set(sub:=nestKeyMap ds images).
  assert(holes:length(map fst grp)<=length(NestedPositivity.grpHoles hi grp)).
  { unfold NestedPositivity.grpHoles,mapIdx;rewrite!length_map,length_combine,length_seq;lia. }
  assert(image_count:length(ds++images)=length ds+length names).
  { unfold images,NestedGroupSubstitution.reorder;rewrite length_app,length_map;reflexivity. }
  assert(image_closed:forall i h,sub i=Some h->bvarBound h=0).
  { intros i h found;unfold sub in found;rewrite FreeVariableReplacementReading.keyMap_append in found.
    apply nth_error_In in found;apply in_app_iff in found as[found|found].
    - exact(proj1(proj2(proj1(Forall_forall _ _)frames h found))).
    - pose proof(NestedSubstitutionReading.reorder_member names(map fst grp)(NestedPositivity.grpHoles hi grp)h members holes found)as inside.
      unfold NestedPositivity.grpHoles,mapIdx in inside;apply in_map_iff in inside as[[i' p][<- inside]];reflexivity. }
  assert(transformed:crest=NestedTelescopeSubstitution.transformed sub lps us canon).
  { pose proof(NestedFrameCrest.checked names(map fst grp)lps us ds(NestedPositivity.grpHoles hi grp)raw canon
      unique levels members holes closed bounded canonical free)as transformed.
    rewrite run in transformed;inversion transformed;reflexivity. }
  assert(actualstrip:InductiveBlocks.stripPis nf(readAt(hi+length grp)crest)=Some
    (NestedTelescopeSubstitution.closedFields(hi+length grp)0(map(NestedTelescopeSubstitution.transformed sub lps us)rawfields),
      closeN(hi+length grp)nf(NestedTelescopeSubstitution.transformed sub lps us tail))).
  { rewrite transformed;unfold readAt;rewrite NestedTelescopeSubstitution.strip_closed,
      (NestedTelescopeSubstitution.strip_transformed _ _ _ _ strip);reflexivity. }
  pose proof(NestedTailSyntax.residual ops env ctx _ _ deriv)as residual;cbn[NestedTailSyntax.ExactTail]in residual;
    rewrite Nat.add_0_r in residual.
  pose proof(residual framed _ _ actualstrip)as tail_reading.
  unfold readAt at 1;rewrite <-map_map,<-NestedResultSyntax.close_args.
  change(getAppArgs(closeN(hi+length grp+nf)0 res))with(getAppArgs(readAt(hi+length grp+nf)res)).
  rewrite tail_reading,NestedResultSyntax.close_args,map_map.
  destruct(NestedResultSyntax.reordered_hole names grp ds hi c selected ltac:(intro n;apply members))as[h[annotation image]].
  destruct(ParameterTelescopeReading.stripPis_bounds nf canon rawfields tail strip(length ds+length names)0 range ltac:(lia))as[tail_range tail_bound].
  apply(NestedResultReading.arguments cval env phi congruent tail(length ds)(length names)nf c indices sub lps us(hi+length grp)
    (NestedFrameFields.sourceFrame cval env phi ds images(hi+length grp)target base)target(hi+h)annotation
    tail_range ltac:(lia)selected leaf image image_closed);[|exact size].
  rewrite <-image_count;apply NestedFrameFields.image_law.
Qed.
End Reading.
End NestedFrameResult.
Print Assumptions NestedFrameResult.result.
