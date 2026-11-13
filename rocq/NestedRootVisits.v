(** Select visits from the actual executed root forest, then identify
    their normal forms with the retained datum. Equal normal forms do
    not imply equal forests, so the retained datum's arbitrary witness
    is never substituted for the executed visits. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedPosFunctional
  NestedRootData NestedDataRows NestedVisitOrder SourcePosTree.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootVisits.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem selected:forall ops env ctx holes ctorRows data roots,
  Forall2(Forall2(NestedRootData.Matches ops env ctx holes))ctorRows data->
  Forall2(fun cs trees=>PosD ops env ctx(ctors[](hiAt ctx 0)(map LParam(ctxLps ctx))
    (ctxParams ctx)(ctxNames ctx)holes cs)trees)ctorRows roots->
  forall m d,In d(nth m data[])->exists visits,
    PosD ops env ctx(tele[](hiAt ctx 0)(NestedRootData.arity d)0(NestedRootData.crest d)
      (NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
    NestedVisitOrder.Included visits(concat roots).
Proof.
  intros ops env ctx holes ctorRows data roots matching executed m d inside.
  destruct(NestedDataRows.datum _ _ _ _ _ _ matching m d inside)
    as[cs[j[cv[nf[row[ctor[source[arity checked]]]]]]]].
  destruct checked as[unique[crestRun[ty[sv[stored[infer[sort[storedWalk rest]]]]]]]].
  destruct(NestedDataRows.forward _ _ _ _ _ executed m cs row)as[trees[selected rootWalk]].
  destruct(NestedVisitOrder.constructor ops env ctx _ _ rootWalk cv nf(nth_error_In _ _ ctor))
    as[crest[kinds[fields[res[visits[actualCrest[walk included]]]]]]].
  cbn[fst snd]in source,arity;rewrite source in crestRun;rewrite crestRun in actualCrest;inversion actualCrest;subst crest.
  rewrite <-arity in walk.
  destruct(NestedPosFunctional.telescope ops env ctx _ _ _ _ _ _ _ _ _ _ _ _ _ storedWalk walk)
    as[kindEq[fieldEq resEq]].
  subst kinds fields res;exists visits;split;[exact walk|].
  intros t member;specialize(included t member).
  unfold SourcePosTree.forest in included|-*;apply in_flat_map in included as[node[nodeIn tIn]].
  apply in_flat_map;exists node;split;[|exact tIn].
  apply in_concat;exists trees;split;[exact(nth_error_In _ _ selected)|exact nodeIn].
Qed.
End NestedRootVisits.
Print Assumptions NestedRootVisits.selected.
