(** Canonical source class data are computed from the recorded families
    and actual named declaration lookup. No externally chosen outside
    datum, member number or universe-parameter record is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockRecursor StoredLfpDatum StoredFamilySelection StoredGroupCoordinates SourceTargetClasses.
Unset Implicit Arguments.
Module SourceCanonicalClasses.
Import BlockInstallation BlockRecursors.
Section Classes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)
  (out:list SourceTargetClasses.Row)(phi:Name->nat)(rho:nat->V).
Definition outside c:=match StoredFamilySelection.select env blocks(majorInd(SourceTargetClasses.major out c))with
  |Some datum=>datum|None=>own end.
Definition outsideMember c:=StoredGroupCoordinates.index(outside c)(majorInd(SourceTargetClasses.major out c)).
Definition outsideCv c:=match Env_find env(majorInd(SourceTargetClasses.major out c))with
  |Some(CIInd cv _)=>cv|_=>InductiveBlocks.defaultCV end.
Definition datum:=SourceTargetClasses.datum own outside out.
Definition levels:=SourceTargetClasses.levels outsideCv out phi.
Definition member:=SourceTargetClasses.member outsideMember p out.
Definition frame:=SourceTargetClasses.frame C M H cval env p out phi rho.
Definition guard:=SourceTargetClasses.guard C M H own cval env p out phi rho.
Definition indices:=SourceTargetClasses.indices C M H own outside outsideMember outsideCv cval env p out phi rho.
Definition carrier:=SourceTargetClasses.carrier C M H own outside outsideMember outsideCv cval env p out phi rho.
Definition injection:=SourceTargetClasses.injection own outside outsideMember outsideCv p out phi.
Definition fitted:=SourceTargetClasses.fitted C M H own outside outsideMember outsideCv cval env p out phi rho.
Theorem selected:forall c selected cv caps,
  majorMember(SourceTargetClasses.major out c)=None->
  StoredFamilySelection.select env blocks(majorInd(SourceTargetClasses.major out c))=Some selected->
  Env_find env(majorInd(SourceTargetClasses.major out c))=Some(CIInd cv caps)->
  datum c=selected /\member c=StoredGroupCoordinates.index selected(majorInd(SourceTargetClasses.major out c)) /\
  levels c=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels(SourceTargetClasses.major out c)).
Proof.
  intros c selected cv caps none chosen found.
  unfold datum,member,levels,SourceTargetClasses.datum,SourceTargetClasses.member,SourceTargetClasses.levels.
  rewrite none;unfold outsideMember,outside,outsideCv;rewrite chosen,found;repeat split;reflexivity.
Qed.
End Classes.
End SourceCanonicalClasses.
Print Assumptions SourceCanonicalClasses.selected.
