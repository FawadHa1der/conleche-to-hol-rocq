(** Every derived positivity frame refers to an actually recorded mutual
    block, with exactly its member names and instantiated former types.
    Coverage is consumed from the persistent stored foundation; no new
    container presentation or semantic conclusion is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity NestedPosDeriv NestGroupFacts StoredLfpDatum
  StoredContainerCoverage StoredContainerGroup.
Import ListNotations.
Unset Implicit Arguments.
Module StoredDerivedGroup.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Coverage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Theorem from_parts:forall hi us ds grp,
  grp<>[]->Name_mem(fst(hd(NAnon,ESort LZero)grp))(ctxNames ctx)=false->
  fst(hd(NAnon,ESort LZero)grp)<>quotName->
  (exists entries,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,entries))->
  NoDup(map fst grp)->
  (forall p,In p grp->exists ni,nestInstType ctx hi(mkNestKey(fst p)us ds)=ret(ni,snd p))->
  map fst grp=fst(hd(NAnon,ESort LZero)grp)::nestFrameMates ctx(fst(hd(NAnon,ESort LZero)grp))->
  exists datum,In datum blocks /\StoredContainerGroup.Facts ctx datum hi us ds grp.
Proof.
  intros hi us ds grp nonempty outside notquot[entries container]unique instances order.
  set(name:=fst(hd(NAnon,ESort LZero)grp))in *.
  destruct(StoredContainerCoverage.container_find ctx name _ _ container)as[cv[caps lookup]].
  rewrite(StoredContainerCoverage.find_matches env ctx blocks cover name)in lookup.
  destruct(StoredContainerCoverage.external env ctx blocks cover name cv caps lookup outside notquot)
    as[datum[recorded[m[bound member]]]].
  pose proof(StoredContainerCoverage.names_length C M H cval presentations datum recorded)as len.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)as metadata.
  assert(head_member:In name(StoredLfpDatum.names datum)).
  { rewrite <-member;unfold StoredLfpDatum.member;apply nth_In;lia. }
  assert(block:nestBlockOf ctx name=StoredLfpDatum.names datum).
  { unfold nestBlockOf;rewrite(StoredContainerCoverage.find_matches env ctx blocks cover name),lookup.
    apply(StoredContainerCoverage.all_names env ctx datum metadata m bound cv caps);rewrite member;exact lookup. }
  assert(complete:forall n,In n(map fst grp)<->In n(StoredLfpDatum.names datum)).
  { intro n;rewrite order,(proj2(NestGroupFacts.mates ctx name)n),block.
    split;[intros[->|inside];assumption|intro inside;right;exact inside]. }
  exists datum;split;[exact recorded|constructor].
  - exact nonempty.
  - exact unique.
  - exact complete.
  - intros p inside.
    assert(named:In(fst p)(StoredLfpDatum.names datum))by(apply complete;apply in_map;exact inside).
    apply In_nth_error in named as[j selected].
    exists j;split;[rewrite <-len;apply nth_error_Some;rewrite selected;discriminate|].
    unfold StoredLfpDatum.member;symmetry;exact(nth_error_nth _ _ NAnon selected).
  - exact instances.
Qed.
Theorem derived:forall ops prog us ds grp trees,
  PosD ops env ctx(frame prog us ds grp)trees->
  exists datum,In datum blocks /\
    StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp.
Proof.
  intros ops prog us ds grp trees deriv;inversion deriv;subst.
  eapply from_parts;eassumption.
Qed.
End Coverage.
End StoredDerivedGroup.
Print Assumptions StoredDerivedGroup.derived.
