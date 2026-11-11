(** The selected node family's parameter counts, actual head-inference
    call and common distinct universe names are obtained from its source
    frame. Constructor-free groups are included through stored metadata. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockInstall BlockPositivity NestedPosDeriv
  StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates
  StoredFrameLevels SourcePosTree SourceNodeRuns SourceNodeList SourceCanonicalNodeGroup.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeMetadata.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem parts:forall ops env ctx prog us ds grp trees,PosD ops env ctx(frame prog us ds grp)trees->exists cs,
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries)) /\
  groupCtors ctx(length ds)(map fst grp)=Some cs /\
  (exists out,opInfer ops env(hiAt ctx(length prog))(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret out) /\
  PosD ops env ctx(ctors(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
    (hiAt ctx(length prog)+length grp)us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)cs)trees.
Proof. intros ops env ctx prog us ds grp trees run;inversion run;subst;exists cs;repeat split;eassumption. Qed.
Section Metadata.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Theorem checked:forall ops t,SourceNodeRuns.Runs ops env ctx t->
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  exists lps,NoDup lps /\length(keyLevels(SourcePosTree.key t))=length lps /\
    (forall psi,length(StoredLfpDatum.params datum psi)=length(keyArgs(SourcePosTree.key t))) /\
    (forall m,m<StoredLfpDatum.members datum->exists cv caps,
      Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps) /\cv_lparams cv=lps) /\
    SourceNodeList.levelParams env(keyName(SourcePosTree.key t))=lps /\
    (forall n,In n(map fst(SourcePosTree.group t))->SourceNodeList.levelParams env n=lps) /\
    exists out,opInfer ops env(hiAt ctx(length(SourcePosTree.ancestor t)))
      (mkAppN(EConst(fst(hd(NAnon,ESort LZero)(SourcePosTree.group t)))(keyLevels(SourcePosTree.key t)))
        (keyArgs(SourcePosTree.key t)))=ret out.
Proof.
  intros ops t run datum.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover ops t run)as[selected[recorded group]].
  fold datum in selected,recorded,group.
  destruct run as[deriv[named rest]].
  destruct(parts ops env ctx _ _ _ _ _ deriv)as[cs[container[collected[inferred walked]]]].
  destruct(StoredFrameLevels.checked C M H env ctx cval datum(syntax datum recorded)(readings datum recorded)
    (StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)ops _ _ _ _ cs _ _ _ _ group container collected walked)
    as[lps[unique[arity[counts[common rows]]]]].
  assert(group_levels:forall n,In n(map fst(SourcePosTree.group t))->SourceNodeList.levelParams env n=lps).
  { intros n member.
    destruct(StoredGroupCoordinates.member V datum n(StoredContainerCoverage.names_length C M H cval presentations datum recorded)
      ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact member))as[bound name].
    destruct(common _ bound)as[cv[caps[found levels]]];rewrite name in found.
    unfold SourceNodeList.levelParams;rewrite found;exact levels. }
  exists lps;split;[exact unique|split;[exact arity|split;[exact counts|split;[exact common|]]]].
  split;[exact(group_levels _ named)|exact(conj group_levels inferred)].
Qed.
End Metadata.
End SourceNodeMetadata.
Print Assumptions SourceNodeMetadata.checked.
