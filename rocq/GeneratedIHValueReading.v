(** The generated IH lambda denotes the constructed dependent function
    over the retained recursive path. Its endpoint uses the actual applied
    recursor prefix, original indices, and field applied to the arguments.
    No pointwise-function equality or application-law premise is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FieldInvariants CtorReturn
  TelescopeRecursiveCalls FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading
  RestoredRecursivePath RestoredPathDomains RecursiveIndexReading TelescopeFunctionReading GeneratedIHReading GeneratedIHTypeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedIHValueReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem ih_value_read:forall ctx ids ds nf fields leaf member,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fields leaf member->ctxNumParams ctx+member<ds->
  forall f dt source target name us params recPrefix field,
  ClosedImages f->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  f(ctxNumParams ctx+member)=Some(mkAppN(EConst name us)params)->Scoped dt recPrefix->Scoped dt field->
  let vs:=restoredVars f ds dt fields in let opened:=replaceFVars(imagesAfter f ds vs)leaf in
  interp cval env phi target(readAt dt(closeLams(map fvarTypeD vs)dt
    (mkAppN recPrefix(skipn(length params)(getAppArgs opened)++[mkAppN field vs]))))=
  MemberHoleFrames.holeFam C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fields)
    (fun ys=>SpineModel.apps(interp cval env phi target(readAt dt recPrefix))
      (map(fun a=>interp cval env phi(HoleMonotonicity.consList ys source)(readAt(ds+length fields)a))(getAppArgs leaf)++
       [SpineModel.apps(interp cval env phi target(readAt dt field))ys])).
Proof.
  intros ctx ids ds nf fields leaf member hp hroot f dt source target name us params recPrefix field hc hs hl hf hm hfield;cbn zeta.
  pose proof(leafPath_open _ _ _ _ _ _ _ hp f dt hc)as ho.
  pose proof(restoredVars_length fields f ds dt)as hlen.
  destruct(RestoredPathDomains.reopened_scope _ _ _ _ _ _ _ hp f dt hc hs)as[hfields hopened].
  pose proof(GeneratedIHTypeReading.body_scoped _ _ _ _ _ recPrefix field(length params)ho hopened hm hfield)as[hbody hbodyb].
  apply(TelescopeFunctionReading.lambda_transfer C M H cval env phi fields(map fvarTypeD(restoredVars f ds dt fields))ds dt source target).
  - exact(RestoredPathDomains.reopened_domains cval env phi _ _ _ _ _ _ _ hp f dt source target hc hs hl).
  - exact hfields.
  - rewrite length_map,hlen;exact hbody.
  - intros ys hy;pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hy)as hylen;
      rewrite ConstructorFieldInvariants.readFields_length in hylen.
    rewrite length_map,hlen;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,!map_app;cbn[map].
    rewrite closeN_mkAppN,SpineModel.interp_apps,!map_map.
    pose proof(GeneratedIHReading.openers_read C M H cval env phi _ _ _ _ _ ho ys target hylen)as hvars;
      unfold readAt,ST in hvars;rewrite hvars.
    pose proof(GeneratedIHReading.old_read C M H cval env phi recPrefix dt hm ys target)as hmread;
      pose proof(GeneratedIHReading.old_read C M H cval env phi field dt hfield ys target)as hfread;
      unfold ST,readAt in hmread,hfread;rewrite hylen in hmread,hfread;rewrite hmread,hfread.
    pose proof(RecursiveIndexReading.ih_indices_read cval env phi _ _ _ _ _ _ _ hp hroot f dt source target name us params hc hs hl hf ys hylen)as hidx;
      unfold ST,readAt in hidx;rewrite hidx;reflexivity.
Qed.
End Reading.
End GeneratedIHValueReading.
Print Assumptions GeneratedIHValueReading.ih_value_read.
