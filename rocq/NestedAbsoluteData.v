(** The absolute-sort loop checks exactly the retained normal telescopes
    of the ordered root data, including arbitrary nested field kinds. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity NestedRootData NestedConstructorOutputs.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAbsoluteData.
Import BlockInstallation BlockPositivity.
Definition Checked ops env ctx d:=exists fvs tail sorts,
  allLevelParamsDefined(ctxLps ctx)(closeTelescope(NestedRootData.fields d)(hiAt ctx 0)(NestedRootData.result d))=true/\
  openPisAtFvars(NestedRootData.arity d)(closeTelescope(NestedRootData.fields d)(hiAt ctx 0)(NestedRootData.result d))(hiAt ctx 0)=Some(fvs,tail)/\
  checkStructFieldSortsI ops env(InductiveBlocks.levelIsProp(ctxSort ctx))false(ctxSort ctx)(hiAt ctx 0)fvs[](NestedRootData.arity d)=ret sorts.
Theorem group:forall ops env ctx holes cs data,
  Forall2(NestedRootData.Matches ops env ctx holes)cs data->
  checkAbsCtorSorts ops env ctx cs(map(NestedConstructorOutputs.output ctx)data)=ret tt->Forall(Checked ops env ctx)data.
Proof.
  intros ops env ctx holes cs data matching;induction matching as[|[cv nf]d cs data match_head matching ih];intro run;[constructor|].
  destruct match_head as[source[count rest]].
  cbn[map NestedConstructorOutputs.output checkAbsCtorSorts]in run.
  apply bind_ok in run as[[][levels run]];apply guard_ok in levels as[levels _].
  apply bind_ok in run as[[fvs tail][opened run]];apply unwrap_ok in opened.
  apply bind_ok in run as[sorts[checks run]].
  constructor.
  - exists fvs,tail,sorts;split;[exact levels|split];rewrite count;assumption.
  - apply ih;exact run.
Qed.
Theorem groups:forall ops env ctx holes css data,
  Forall2(Forall2(NestedRootData.Matches ops env ctx holes))css data->
  checkAbsCtorSortsAll ops env ctx css(map(map(NestedConstructorOutputs.output ctx))data)=ret tt->
  Forall(Forall(Checked ops env ctx))data.
Proof.
  intros ops env ctx holes css data matching;induction matching;intro run;[constructor|].
  cbn[map checkAbsCtorSortsAll]in run;apply bind_ok in run as[[][head tail]].
  constructor;[exact(group ops env ctx holes x y H head)|apply IHmatching;exact tail].
Qed.
End NestedAbsoluteData.
Print Assumptions NestedAbsoluteData.groups.
