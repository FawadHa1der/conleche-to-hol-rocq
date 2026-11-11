(** Actual accepted flat/own blocks preserve the full installed foundation.
    The final model is the identical constructive witness used by projection,
    eta, unit and recursor proofs. Runtime evidence is derived here, not a
    caller-supplied conclusion. Auxiliary nested classes remain outside the
    explicit flat/own scope of this construction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail HoleAcc CoreKnot EnvironmentGrowth
  SourceFoundation SourceOwnTargets SourceModelExtension GeneralBlockFoundation
  GeneralBlockConstruction GeneralBlockRecursorConstruction GeneralBlockCheckedRecursors
  GeneralFlatCheckedConstruction GeneralOwnBlockRecursors.
Unset Implicit Arguments.
Module GeneralFlatBlockFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis foundation:SourceFoundation.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Hypothesis pass:checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q.
Hypothesis flat:nestKindsFlat(passKinds q)=true.
Hypothesis own:SourceOwnTargets.Own(passClasses q).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem constructed:exists built:GeneralBlockConstruction.Result C M H env old ops raw q out,
  exists witness:GeneralBlockRecursorConstruction.Witness C M H env old ops raw q out built decl,
    GeneralBlockCheckedRecursors.Holds C M H env old ops raw q out built decl witness /\
    SourceFoundation.Holds C M H out(GeneralBlockConstruction.final C M H env old ops raw q out built).
Proof.
  pose proof(SourceFoundation.semantic C M H env old foundation)as sem.
  pose proof(SourceFoundation.resolution C M H env old foundation)as rawSupport.
  destruct(GeneralFlatCheckedConstruction.constructed C M H env old mode fuel sourceNp decl raw q out
    shape sem rawSupport verified accepted pass flat own OccChoice TupleExt TreeMeta)as[built[witness checked]].
  exists built,witness;split;[exact checked|].
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hc[hn[q'[hpass htail]]]].
  rewrite pass in hpass;inversion hpass;subst q'.
  eapply GeneralBlockFoundation.assemble with(sourceNp:=sourceNp)(decl:=decl)(result:=built);try eassumption.
  eapply GeneralOwnBlockRecursors.installed with(sourceNp:=sourceNp)(decl:=decl)(result:=built)(witness:=witness);eassumption.
Qed.
Theorem model:exists next:EnvModel out,SourceFoundation.Holds C M H out next /\
  SourceModelExtension.Holds env(em_cval old)out(em_cval next).
Proof.
  destruct constructed as[built[witness[checked state]]].
  exists(GeneralBlockConstruction.final C M H env old ops raw q out built);split;[exact state|].
  eapply SourceModelExtension.trans;[|exact(GeneralBlockConstruction.final_growth C M H env old ops raw q out built)].
  apply SourceModelExtension.grows;eapply EnvironmentGrowth.grows_trans.
  - exact(GeneralBlockConstruction.first_growth C M H env old ops raw q out built).
  - exact(GeneralBlockConstruction.middle_growth C M H env old ops raw q out built).
Qed.
End Foundation.
End GeneralFlatBlockFoundation.
Print Assumptions GeneralFlatBlockFoundation.model.
