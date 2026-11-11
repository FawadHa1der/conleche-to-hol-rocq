(** An outside class matches a real positivity node through the actual
    targetClassMatch run. Canonical family selection is shared by group
    members, and the checked universe comparison gives pointwise equal
    preserving valuations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck NestedPosDeriv
  SourcePosTree SourceNodeReadback SourceNodeList SourceTargetClasses SourceCanonicalClasses
  StoredLfpDatum StoredContainerCoverage StoredFamilySelection StoredGroupCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeMatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition Matches ops env p formerTys ctx major t:=
  majorMember major=None /\In(majorInd major)(map fst(SourcePosTree.group t)) /\
  targetClassMatch ops env p formerTys(majorOpeners major)(majorLevels major)(majorArgs major)
    (keyLevels(SourcePosTree.key t))
    (map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t)))=ret true.
Theorem checked_levels:forall ops env p formerTys ctx major t,Matches ops env p formerTys ctx major t->
  UniverseCompare.isEquivList(majorLevels major)(keyLevels(SourcePosTree.key t))=Some true.
Proof.
  intros ops env p formerTys ctx major t[_[_ run]];unfold targetClassMatch in run.
  destruct(UniverseCompare.isEquivList(majorLevels major)(keyLevels(SourcePosTree.key t)))as[[|]|]eqn:levels;
    try discriminate;reflexivity.
Qed.
Lemma preserving_congr:forall phi ks us vs,map(Level_eval phi)us=map(Level_eval phi)vs->
  forall n,UniverseCompare.substFn phi ks us n=UniverseCompare.substFn phi ks vs n.
Proof.
  intros phi ks;induction ks as[|k ks ih];intros[|u us][|v vs]equal n;
    unfold UniverseCompare.substFn;cbn[UniverseCompare.substGo];try reflexivity;try discriminate.
  inversion equal;subst;destruct(Name_eqb k n);[assumption|apply ih;assumption].
Qed.
Theorem same_family:forall V env ctx(blocks:list(StoredLfpDatum.Data V)),
  StoredContainerCoverage.Cover env ctx blocks->
  (forall datum,In datum blocks->length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum)->
  forall own datum n n',In datum blocks->In n(StoredLfpDatum.names datum)->In n'(StoredLfpDatum.names datum)->
  SourceNodeList.selected own blocks env n=SourceNodeList.selected own blocks env n'.
Proof.
  intros V env ctx blocks cover names own datum n n' recorded member member'.
  destruct(StoredGroupCoordinates.member V datum n(names datum recorded)member)as[bound equal].
  destruct(StoredGroupCoordinates.member V datum n'(names datum recorded)member')as[bound' equal'].
  pose proof(StoredFamilySelection.same_members env ctx blocks cover datum recorded _ _ bound bound')as selected.
  rewrite equal,equal' in selected;unfold SourceNodeList.selected;rewrite selected;reflexivity.
Qed.
Theorem class_family:forall V env ctx(blocks:list(StoredLfpDatum.Data V)),
  StoredContainerCoverage.Cover env ctx blocks->
  (forall datum,In datum blocks->length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum)->
  forall own out c t datum,majorMember(SourceTargetClasses.major out c)=None->
  In datum blocks->In(majorInd(SourceTargetClasses.major out c))(StoredLfpDatum.names datum)->
  In(keyName(SourcePosTree.key t))(StoredLfpDatum.names datum)->
  SourceCanonicalClasses.datum own blocks env out c=
    SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)).
Proof.
  intros V env ctx blocks cover names own out c t datum none recorded major_member key_member.
  unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite none.
  change(SourceNodeList.selected own blocks env(majorInd(SourceTargetClasses.major out c))=
    SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))).
  exact(same_family V env ctx blocks cover names own datum _ _ recorded major_member key_member).
Qed.
Theorem class_levels:forall ops env p formerTys ctx out c t phi,
  Matches ops env p formerTys ctx(SourceTargetClasses.major out c)t->
  SourceNodeList.levelParams env(majorInd(SourceTargetClasses.major out c))=
    SourceNodeList.levelParams env(keyName(SourcePosTree.key t))->
  forall cv caps,Env_find env(majorInd(SourceTargetClasses.major out c))=Some(CIInd cv caps)->forall n,
  SourceCanonicalClasses.levels env out phi c n=
    UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))n.
Proof.
  intros ops env p formerTys ctx out c t phi matched common cv caps found n.
  destruct matched as[none[member run]].
  unfold SourceCanonicalClasses.levels,SourceTargetClasses.levels;rewrite none.
  unfold SourceCanonicalClasses.outsideCv;rewrite found.
  unfold SourceNodeList.levelParams in common at 1;rewrite found in common;cbn[toConstantVal]in common;rewrite common.
  apply preserving_congr;apply UniverseCompare.isEquivList_sound.
  exact(checked_levels ops env p formerTys ctx(SourceTargetClasses.major out c)t(conj none(conj member run))).
Qed.
End SourceNodeMatch.
Print Assumptions SourceNodeMatch.class_family.
Print Assumptions SourceNodeMatch.class_levels.
