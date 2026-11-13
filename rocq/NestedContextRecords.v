(** Reindex the entire retained visit forest and its constructor table,
    not merely one positivity judgment. The concrete stored records remain
    byte-for-byte the same because hole read-back ignores ctxFind. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv
  NestedContextReindex SourcePosTree SourceNodeRuns NestedPosRecords.
Import ListNotations.
Unset Implicit Arguments.
Module NestedContextRecords.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Records.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(find n).
Hypothesis containers:forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer next n.
Hypothesis groups:forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,
  groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors next np(n::nestFrameMates ctx n).
Local Lemma derived:forall ops env j ts,PosD ops env ctx j ts<->PosD ops env next j ts.
Proof. apply NestedContextReindex.derivation_iff;assumption. Qed.
Theorem runs:forall ops env t,SourceNodeRuns.Runs ops env ctx t<->SourceNodeRuns.Runs ops env next t.
Proof. intros;unfold SourceNodeRuns.Runs;rewrite <-derived;reflexivity. Qed.
Theorem ctors:forall ops env tbl prog hi us ds names holes cs,
  NestedPosRecords.CtorsRec ops env ctx tbl prog hi us ds names holes cs<->
  NestedPosRecords.CtorsRec ops env next tbl prog hi us ds names holes cs.
Proof.
  intros;unfold NestedPosRecords.CtorsRec;split;intros recorded x member crest ks nds cur trees run visit.
  - rewrite <-(NestedContextReindex.ctor_record ctx find prog hi us ds(fst x)nds cur).
    eapply recorded;[exact member|exact run|apply(proj2(derived ops env _ _));exact visit].
  - rewrite(NestedContextReindex.ctor_record ctx find prog hi us ds(fst x)nds cur).
    eapply recorded;[exact member|exact run|apply(proj1(derived ops env _ _));exact visit].
Qed.
Theorem frame:forall ops env tbl prog us ds grp,
  Name_mem(fst(hd(NAnon,ESort LZero)grp))(ctxNames ctx)=false->
  fst(hd(NAnon,ESort LZero)grp)<>quotName->
  map fst grp=fst(hd(NAnon,ESort LZero)grp)::nestFrameMates ctx(fst(hd(NAnon,ESort LZero)grp))->
  NestedPosRecords.FrameRec ops env ctx tbl prog us ds grp<->
  NestedPosRecords.FrameRec ops env next tbl prog us ds grp.
Proof.
  intros ops env tbl prog us ds grp outside nonquot names;unfold NestedPosRecords.FrameRec.
  assert(same:forall np,groupCtors ctx np(map fst grp)=groupCtors next np(map fst grp)).
  { intro np;rewrite names;apply groups;assumption. }
  split;intros recorded cs run.
  - apply(proj1(ctors ops env _ _ _ _ _ _ _ _));apply recorded;rewrite same;exact run.
  - apply(proj2(ctors ops env _ _ _ _ _ _ _ _));apply recorded;rewrite <-same;exact run.
Qed.
Theorem recorded_frame:forall ops env tbl prog us ds grp trees,
  PosD ops env ctx(NestedPositivity.frame prog us ds grp)trees->
  NestedPosRecords.FrameRec ops env ctx tbl prog us ds grp<->
  NestedPosRecords.FrameRec ops env next tbl prog us ds grp.
Proof. intros ops env tbl prog us ds grp trees visit;inversion visit;subst;apply frame;assumption. Qed.
Theorem trees:forall ops env tbl ts,
  SourceNodeRuns.Forest ops env ctx ts->
  NestedPosRecords.TreeRec ops env ctx tbl ts<->NestedPosRecords.TreeRec ops env next tbl ts.
Proof.
  intros ops env tbl ts checked;split;intro recorded;revert checked;
    induction recorded;intro checked;[constructor| |constructor|].
  - unfold SourceNodeRuns.Forest,SourcePosTree.forest in checked;
      cbn[flat_map SourcePosTree.nodes List.app]in checked.
    apply Forall_cons_iff in checked as[head restChecked];apply Forall_app in restChecked as[kidsChecked tailChecked].
    constructor.
    + apply(proj1(recorded_frame ops env _ _ _ _ _ _ (proj1 head)));exact H.
    + apply IHrecorded1;exact kidsChecked.
    + apply IHrecorded2;exact tailChecked.
  - unfold SourceNodeRuns.Forest,SourcePosTree.forest in checked;
      cbn[flat_map SourcePosTree.nodes List.app]in checked.
    apply Forall_cons_iff in checked as[head restChecked];apply Forall_app in restChecked as[kidsChecked tailChecked].
    constructor.
    + apply(proj2(recorded_frame ops env _ _ _ _ _ _ (proj1 head)));exact H.
    + apply IHrecorded1;exact kidsChecked.
    + apply IHrecorded2;exact tailChecked.
Qed.
End Records.
End NestedContextRecords.
Print Assumptions NestedContextRecords.trees.
