(** Accepted flat positivity records exactly the data used by the LFP.
    The state table's restored source types are derived from DatumMatches;
    this is the table consumed by classCtorOf during recursor generation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatBlockAccess CtorWalkFacts CtorDataExtraction FlatStateTable.
Import ListNotations.
Unset Implicit Arguments.
Module FlatRecordedData.
Import BlockInstallation BlockPositivity ConstructorWalkFacts ConstructorDataExtraction.
Definition record ctx(ca:ConstantVal*nat)d:=nestCtorNf ctx[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(fst ca)
  (FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d).
Fixpoint group ctx(cs:list(ConstantVal*nat))(ds:list FlatBlockAccessibility.CtorDatum):=match cs,ds with
  |ca::cs,d::ds=>record ctx ca d::group ctx cs ds|_,_=>[]end.
Fixpoint block ctx(css:list(list(ConstantVal*nat)))(ds:list(list FlatBlockAccessibility.CtorDatum)):=match css,ds with
  |cs::css,d::ds=>group ctx cs d++block ctx css ds|_,_=>[]end.
Theorem group_entries:forall ops env ctx holes cs outs ds,
  ListTriple(DatumMatches ops env ctx holes)cs outs ds->
  FlatStateTable.entries ctx[](map LParam(ctxLps ctx))(ctxParams ctx)cs outs=group ctx cs ds.
Proof.
  intros ops env ctx holes cs outs ds ht;induction ht;[reflexivity|].
  cbn[FlatStateTable.entries group];rewrite IHht;f_equal.
  destruct H as[hc[hn[ho hrest]]];subst y;reflexivity.
Qed.
Theorem block_entries:forall ops env ctx holes css outs ds,
  ListTriple(ListTriple(DatumMatches ops env ctx holes))css outs ds->FlatStateTable.rootEntries ctx css outs=block ctx css ds.
Proof.
  intros ops env ctx holes css outs ds ht;induction ht;[reflexivity|].
  cbn[FlatStateTable.rootEntries block];rewrite(group_entries ops env ctx holes _ _ _ H),IHht;reflexivity.
Qed.
Theorem accepted_table:forall ops env find p cvs css kinds normals st,
  checkBlockPositivity ops env find p cvs css=ret(kinds,(normals,st))->nestKindsFlat kinds=true->
  exists ctx holes outs ds,blockNestCtx p cvs find=ret(ctx,holes) /\
    ListTriple(ListTriple(DatumMatches ops env ctx holes))css outs ds /\
    kinds=map(map fst)outs /\ normals=map(map snd)outs /\ st=mkNestState[][](block ctx css ds).
Proof.
  intros ops env find p cvs css kinds normals st hr hk.
  destruct(checkBlockPositivity_run _ _ _ _ _ _ _ _ _ hr)as[ctx[holes[outs[hc[hu[ho[hs[hks hns]]]]]]]].
  rewrite hks in hk;pose proof(kindsFlat_outputs outs hk)as hflat.
  destruct(nestRoot_flat_data ops env ctx holes css emptyState outs st ho hflat)as[ds hd].
  exists ctx,holes,outs,ds;split;[exact hc|split;[exact hd|split;[exact hks|split;[exact hns|]]]].
  rewrite(FlatStateTable.nestRoot_state ops env ctx holes css emptyState outs st ho hflat),(block_entries ops env ctx holes css outs ds hd);reflexivity.
Qed.
Theorem group_names:forall ctx cs ds,length cs=length ds->map nfCtor(group ctx cs ds)=map(fun ca=>cv_name(fst ca))cs.
Proof.
  intros ctx cs;induction cs;intros[|d ds]hl;simpl in *;try discriminate;[reflexivity|rewrite IHcs by congruence;reflexivity].
Qed.
Theorem block_names:forall ops env ctx holes css outs ds,
  ListTriple(ListTriple(DatumMatches ops env ctx holes))css outs ds->
  map nfCtor(block ctx css ds)=map(fun ca=>cv_name(fst ca))(concat css).
Proof.
  intros ops env ctx holes css outs ds ht;induction ht;[reflexivity|].
  cbn[block concat];rewrite !map_app,IHht;f_equal;apply group_names.
  clear IHht;induction H;simpl;congruence.
Qed.
Lemma own_seeds_nil:forall ctx holes ms,
  Forall(fun m=>exists t,BlockRecursors.majorMember m=Some t)ms->GeneratedRecursorCheck.classSeeds ctx holes ms=[].
Proof.
  intros ctx holes ms hm;induction hm;[reflexivity|].
  unfold GeneratedRecursorCheck.classSeeds in *;cbn[filterMap];destruct H as[t ht];rewrite ht;exact IHhm.
Qed.
Theorem own_seeds_state:forall ops env ctx holes ms st st',
  Forall(fun m=>exists t,BlockRecursors.majorMember m=Some t)ms->
  nestSeeds ops env ctx(GeneratedRecursorCheck.classSeeds ctx holes ms)st=ret st'->st'=st.
Proof. intros ops env ctx holes ms st st' hm hr;rewrite(own_seeds_nil ctx holes ms hm)in hr;inversion hr;reflexivity. Qed.
End FlatRecordedData.
Print Assumptions FlatRecordedData.accepted_table.
