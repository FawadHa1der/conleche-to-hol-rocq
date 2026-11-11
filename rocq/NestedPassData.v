(** Exact ordered source data from the executed full positivity evidence.
    Every root constructor remains linked to the final normal-form table;
    auxiliary records may coexist there and need not be discarded. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail NestedPassDerivation
  NestedRootData NestedRootDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPassData.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Theorem extract:forall ops q,NestedPassDerivation.Evidence ops q->
  exists ctx holes data,blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)/\
    Forall2(Forall2(NestedRootData.Matches ops(passEnv q)ctx holes))(passCtors q)data/\
    Forall(Forall(fun d=>In(NestedRootData.record ctx d)(passTable q)))data.
Proof.
  intros ops q[ctx[holes[roots[seeds[st[context[table[cache[records[deriv rest]]]]]]]]]].
  destruct(NestedRootData.groups ops(passEnv q)ctx holes(passCtors q)roots deriv)as[data matching].
  exists ctx,holes,data;split;[exact context|split;[exact matching|]].
  clear cache deriv rest roots seeds context.
  rewrite <-table in records|-*;revert records;induction matching;intro records;[constructor|].
  constructor.
  - apply Forall_forall;intros d inside;apply(NestedRootData.recorded ops(passEnv q)ctx holes x y(stateCtorNfs st)H);
      [apply records;left;reflexivity|exact inside].
  - apply IHmatching;intros cs inside;apply records;right;exact inside.
Qed.
End NestedPassData.
Print Assumptions NestedPassData.extract.
