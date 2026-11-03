(** Interpretation of the exact generated IH type. Its dependent domains,
    original member indices, motive value and applied field value are all
    preserved through restoration and reopening. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldInvariants CtorReturn
  RecursiveHypothesis TelescopeRecursiveCalls FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading
  RestoredRecursivePath RestoredPathDomains RecursiveIndexReading TelescopeFunctionReading GeneratedIHReading RecordedFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedIHTypeReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Lemma skip_member:forall A(n:nat)(xs:list A)x,In x(skipn n xs)->In x xs.
Proof. intros A n;induction n;intros[|a xs]x hx;try contradiction;[exact hx|right;apply(IHn xs x hx)]. Qed.
Theorem body_scoped:forall n w dt vs leaf motive field np,
  openPisAtFvars n w dt=Some(vs,leaf)->Scoped(dt+n)leaf->Scoped dt motive->Scoped dt field->
  Scoped(dt+n)(mkAppN motive(skipn np(getAppArgs leaf)++[mkAppN field vs])).
Proof.
  intros n w dt vs leaf motive field np ho hl hm hf.
  pose proof(openPisAtFvars_vars _ _ _ _ _ ho)as[hlen hvs].
  apply RecordedFieldReading.apps_scope;[destruct hm;split;lia|].
  apply Forall_forall;intros a ha;apply in_app_iff in ha as[ha|ha].
  - apply(RecursiveIndexReading.args_scoped leaf(dt+n)hl a);eapply skip_member;exact ha.
  - destruct ha as[<-|[]];apply RecordedFieldReading.apps_scope;[destruct hf;split;lia|].
    apply Forall_forall;intros v hv;apply In_nth_error in hv as[i hi];destruct(hvs i v hi)as[ty ->].
    assert(i<length vs)by(apply nth_error_Some;rewrite hi;discriminate);split;cbn[fvarRange bvarBound];lia.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem ih_type_read:forall ctx ids ds nf fields leaf member,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fields leaf member->ctxNumParams ctx+member<ds->
  forall f dt source target name us params motive field,
  ClosedImages f->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  f(ctxNumParams ctx+member)=Some(mkAppN(EConst name us)params)->Scoped dt motive->Scoped dt field->
  let vs:=restoredVars f ds dt fields in let opened:=replaceFVars(imagesAfter f ds vs)leaf in
  interp cval env phi target(readAt dt(closeTelescope(map fvarTypeD vs)dt
    (mkAppN motive(skipn(length params)(getAppArgs opened)++[mkAppN field vs]))))=
  RecursiveHypothesis.piArgs C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fields)
    (fun ys=>SpineModel.apps(interp cval env phi target(readAt dt motive))
      (map(fun a=>interp cval env phi(HoleMonotonicity.consList ys source)(readAt(ds+length fields)a))(getAppArgs leaf)++
       [SpineModel.apps(interp cval env phi target(readAt dt field))ys])).
Proof.
  intros ctx ids ds nf fields leaf member hp hroot f dt source target name us params motive field hc hs hl hf hm hfield;cbn zeta.
  pose proof(leafPath_open _ _ _ _ _ _ _ hp f dt hc)as ho.
  pose proof(restoredVars_length fields f ds dt)as hlen.
  destruct(RestoredPathDomains.reopened_scope _ _ _ _ _ _ _ hp f dt hc hs)as[hfields hopened].
  pose proof(body_scoped _ _ _ _ _ motive field(length params)ho hopened hm hfield)as[hbody hbodyb].
  apply(TelescopeFunctionReading.type_transfer C M H cval env phi fields(map fvarTypeD(restoredVars f ds dt fields))ds dt source target).
  - exact(RestoredPathDomains.reopened_domains cval env phi _ _ _ _ _ _ _ hp f dt source target hc hs hl).
  - exact hfields.
  - rewrite length_map,hlen;exact hbody.
  - intros ys hy;pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hy)as hylen;
      rewrite ConstructorFieldInvariants.readFields_length in hylen.
    rewrite length_map,hlen;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,!map_app;cbn[map].
    rewrite closeN_mkAppN,SpineModel.interp_apps,!map_map.
    pose proof(GeneratedIHReading.openers_read C M H cval env phi _ _ _ _ _ ho ys target hylen)as hvars;
      unfold readAt,ST in hvars;rewrite hvars.
    pose proof(GeneratedIHReading.old_read C M H cval env phi motive dt hm ys target)as hmread;
      pose proof(GeneratedIHReading.old_read C M H cval env phi field dt hfield ys target)as hfread;
      unfold ST,readAt in hmread,hfread;rewrite hylen in hmread,hfread;rewrite hmread,hfread.
    pose proof(RecursiveIndexReading.ih_indices_read cval env phi _ _ _ _ _ _ _ hp hroot f dt source target name us params hc hs hl hf ys hylen)as hidx;
      unfold ST,readAt in hidx;rewrite hidx;reflexivity.
Qed.
End Reading.
End GeneratedIHTypeReading.
Print Assumptions GeneratedIHTypeReading.ih_type_read.
