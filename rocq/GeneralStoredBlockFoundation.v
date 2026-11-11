(** The executed flat/own block constructs a complete persistent stored
    foundation in the same final model, with exact ordered coverage. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail HoleAcc CoreKnot EnvironmentGrowth
  SourceFoundation SourceOwnTargets SourceModelExtension GeneralBlockFoundation
  GeneralBlockConstruction GeneralBlockRecursorConstruction GeneralBlockCheckedRecursors
  GeneralFlatCheckedConstruction GeneralOwnBlockRecursors GeneralFlatBlockFoundation
  StoredLevelSyntax GeneralStoredLevelSyntax GeneralStoredDatum GeneralStoredClause GeneralStoredMetadata GeneralStoredCoverage SourceStoredFoundation
  StoredLfpDatum StoredContainerCoverage StoredCoverageTransport StoredPresentationVisibility StoredPresentationAppend
  GeneralConstructedFields.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredBlockFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceStoredFoundation.State C M H env old.
Local Definition foundation:=SourceStoredFoundation.foundation C M H env old prior.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Hypothesis pass:checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret q.
Hypothesis flat:nestKindsFlat(passKinds q)=true.
Hypothesis own:SourceOwnTargets.Own(passClasses q).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model:exists next:EnvModel out,inhabited(SourceStoredFoundation.State C M H out next) /\
  SourceModelExtension.Holds env(em_cval old)out(em_cval next).
Proof.
  destruct(GeneralFlatBlockFoundation.constructed C M H env old mode fuel sourceNp decl raw q out
    shape foundation verified accepted pass flat own OccChoice TupleExt TreeMeta)as[built[witness[checked found]]].
  pose(datum:=GeneralStoredDatum.datum C M H env old mode fuel raw q out built).
  pose(next:=GeneralBlockConstruction.final C M H env old ops raw q out built).
  pose proof(GeneralConstructedFields.old_extension C M H env old ops raw q out built)as growth.
  pose proof(SourceFoundation.semantic C M H env old foundation)as installed.
  pose proof(SourceFoundation.resolution C M H env old foundation)as resolution.
  assert(clause:StoredLfpDatum.Clause C M H datum(em_cval next)).
  { eapply GeneralStoredClause.clause with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  assert(metadata:StoredContainerCoverage.BlockOk out(StoredCoverageTransport.context out)datum).
  { eapply GeneralStoredMetadata.metadata with(sourceNp:=sourceNp)(decl:=decl);try eassumption;reflexivity. }
  assert(visible:StoredPresentationVisibility.Visible out datum).
  { apply(StoredPresentationVisibility.own V out(StoredCoverageTransport.context out)datum(fun _=>eq_refl)eq_refl metadata). }
  pose(added:=StoredPresentationVisibility.cons C M H out(em_cval next)datum eq_refl clause visible
    (StoredPresentationVisibility.empty C M H out(em_cval next))).
  pose(previous:=StoredPresentationVisibility.transport C M H env out(em_cval old)(em_cval next)growth
    (SourceStoredFoundation.stored C M H env old prior)).
  pose(recorded:=StoredPresentationAppend.append C M H out(em_cval next)previous added).
  assert(tail:checkBlockTail ops decl q=ret out).
  { destruct(checkBlock_run _ _ _ _ _ accepted)as[hc[hn[q'[hp ht]]]];rewrite pass in hp;inversion hp;subst q';exact ht. }
  destruct(GeneralStoredCoverage.extend C M H env old mode fuel sourceNp decl raw q out built shape accepted tail
    (SourceStoredFoundation.blocks C M H env old prior)
    (SourceStoredFoundation.constructor_names C M H env old prior)
    (SourceStoredFoundation.families C M H env old prior)
    (SourceStoredFoundation.metadata C M H env old prior))as[names[families complete]].
  assert(widths:forall d,In d(SourceStoredFoundation.blocks C M H env old prior++[datum])->
    StoredLfpDatum.width d=StoredLfpDatum.members d).
  { intros d inside;apply in_app_iff in inside as[inside|inside].
    - exact(SourceStoredFoundation.widths C M H env old prior d inside).
    - destruct inside as[<-|[]];reflexivity. }
  assert(level_syntax:forall d,In d(SourceStoredFoundation.blocks C M H env old prior++[datum])->StoredLevelSyntax.Holds d).
  { intros d inside;apply in_app_iff in inside as[inside|inside].
    - exact(SourceStoredFoundation.level_syntax C M H env old prior d inside).
    - destruct inside as[<-|[]];apply GeneralStoredLevelSyntax.holds. }
  exists next;split;[|exact growth];constructor.
  refine({|SourceStoredFoundation.foundation:=found;SourceStoredFoundation.stored:=recorded;
    SourceStoredFoundation.constructor_names:=names;SourceStoredFoundation.families:=families;
    SourceStoredFoundation.metadata:=complete;SourceStoredFoundation.widths:=widths;SourceStoredFoundation.level_syntax:=level_syntax|}).
Qed.
End Foundation.
End GeneralStoredBlockFoundation.
Print Assumptions GeneralStoredBlockFoundation.model.
