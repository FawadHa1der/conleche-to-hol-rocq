(** Generated recursive lambdas read their newly installed recursor names
    in the later model, while the dependent telescope and recursive index
    values retain the original checked model. The bridge uses exact name
    resolution and actual environment growth, not operational monotonicity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ReadNameSupport Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FieldInvariants CtorReturn
  TelescopeRecursiveCalls FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading
  RestoredRecursivePath RestoredPathDomains RecursiveIndexReading TelescopeFunctionReading GeneratedIHReading GeneratedIHTypeReading GrowingTelescopeFunction GeneratedMinorResolution EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingIHValueReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Hypothesis growth:EnvironmentGrowth.Grows env cval env' cval'.
Theorem ih_value_read:forall ctx ids ds nf fields leaf member,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fields leaf member->ctxNumParams ctx+member<ds->
  forall f dt source target name us params recPrefix field,
  ClosedImages f->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  GeneratedMinorResolution.Resolves env(replaceFVars f nf)->
  f(ctxNumParams ctx+member)=Some(mkAppN(EConst name us)params)->Scoped dt recPrefix->Scoped dt field->
  let vs:=restoredVars f ds dt fields in let opened:=replaceFVars(imagesAfter f ds vs)leaf in
  interp cval' env' phi target(readAt dt(closeLams(map fvarTypeD vs)dt
    (mkAppN recPrefix(skipn(length params)(getAppArgs opened)++[mkAppN field vs]))))=
  MemberHoleFrames.holeFam C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fields)
    (fun ys=>SpineModel.apps(interp cval' env' phi target(readAt dt recPrefix))
      (map(fun a=>interp cval env phi(HoleMonotonicity.consList ys source)(readAt(ds+length fields)a))(getAppArgs leaf)++
       [SpineModel.apps(interp cval' env' phi target(readAt dt field))ys])).
Proof.
  intros ctx ids ds nf fields leaf member hp hroot f dt source target name us params recPrefix field hc hs hl hresolved hf hm hfield;cbn zeta.
  pose proof(leafPath_open _ _ _ _ _ _ _ hp f dt hc)as ho.
  pose proof(restoredVars_length fields f ds dt)as hlen.
  destruct(RestoredPathDomains.reopened_scope _ _ _ _ _ _ _ hp f dt hc hs)as[hfields hopened].
  pose proof(GeneratedIHTypeReading.body_scoped _ _ _ _ _ recPrefix field(length params)ho hopened hm hfield)as[hbody hbodyb].
  destruct(GeneratedMinorResolution.open_domains _ _ _ _ _ ho env hresolved)as[hdomains hleaf].
  apply(GrowingTelescopeFunction.lambda_transfer C M H cval cval' env env' phi growth fields(map fvarTypeD(restoredVars f ds dt fields))ds dt source target).
  - exact(RestoredPathDomains.reopened_domains cval env phi _ _ _ _ _ _ _ hp f dt source target hc hs hl).
  - exact hdomains.
  - exact hfields.
  - rewrite length_map,hlen;exact hbody.
  - intros ys hy;pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hy)as hylen;
      rewrite ConstructorFieldInvariants.readFields_length in hylen.
    rewrite length_map,hlen;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,!map_app;cbn[map].
    rewrite closeN_mkAppN,SpineModel.interp_apps,!map_map.
    pose proof(GeneratedIHReading.openers_read C M H cval' env' phi _ _ _ _ _ ho ys target hylen)as hvars;
      unfold readAt,ST in hvars;rewrite hvars.
    pose proof(GeneratedIHReading.old_read C M H cval' env' phi recPrefix dt hm ys target)as hmread;
      pose proof(GeneratedIHReading.old_read C M H cval' env' phi field dt hfield ys target)as hfread;
      unfold ST,readAt in hmread,hfread;rewrite hylen in hmread,hfread;rewrite hmread,hfread.
    pose proof(RecursiveIndexReading.ih_indices_read cval env phi _ _ _ _ _ _ _ hp hroot f dt source target name us params hc hs hl hf ys hylen)as hidx;
      unfold ST,readAt in hidx.
    assert(hindices:map(fun a=>interp cval' env' phi(HoleMonotonicity.consList ys target)(closeN(dt+length fields)0 a))
        (skipn(length params)(getAppArgs(replaceFVars(imagesAfter f ds(restoredVars f ds dt fields))leaf)))=
      map(fun a=>interp cval env phi(HoleMonotonicity.consList ys target)(closeN(dt+length fields)0 a))
        (skipn(length params)(getAppArgs(replaceFVars(imagesAfter f ds(restoredVars f ds dt fields))leaf)))).
    { apply map_ext_in;intros a ha;apply(ReadNameSupport.reading cval cval' env env'(GrowingReading.lookup _ _ _ _ growth)(GrowingReading.values _ _ _ _ growth)).
      apply GeneratedMinorResolution.read_resolves.
      pose proof(GeneratedMinorResolution.args_resolve _ env hleaf)as hargs;rewrite Forall_forall in hargs;apply hargs.
      rewrite <-(firstn_skipn(length params)(getAppArgs(replaceFVars(imagesAfter f ds(restoredVars f ds dt fields))leaf)));
        apply in_or_app;right;exact ha. }
    unfold ST in hindices;rewrite hindices,hidx;reflexivity.
Qed.
End Reading.
End GrowingIHValueReading.
Print Assumptions GrowingIHValueReading.ih_value_read.
