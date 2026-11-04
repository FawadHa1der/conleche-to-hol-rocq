(** Exact outer operation/ground loops for hoistTargets. The name index
    resolves only valid record positions, so every closure runs to the
    empty stack under the proved finite bound, without a truncation case. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax NatOperationChecks SourceUsedConstants SourceHoistWalk SourceHoistIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistTargets.
Module W:=SourceHoistWalk.
Module X:=SourceHoistIndex.
Definition ground ds i target g:=match X.get(X.build ds)g with
  | None=>target|Some j=>if i <? j then W.walk i(X.degree ds i)(X.edges ds i)target[j]else target end.
Definition record ds i target d:=match SourceUsedConstants.operation d with
  | None=>target|Some c=>fold_left(ground ds i)(NatOperationChecks.natOpDeps c)target end.
Fixpoint scan ds i records target:=match records with
  | []=>target|d::rest=>scan ds(S i)rest(record ds i target d)end.
Definition targets ds:=scan ds 0 ds(repeat None(length ds)).
Theorem ground_runs : forall ds i target g j,length target=length ds ->
  X.get(X.build ds)g=Some j ->(i <? j)=true ->
  W.Run i(X.edges ds i)target[j](ground ds i target g).
Proof.
  intros ds i target g j hl hj hi;unfold ground;rewrite hj,hi.
  apply W.complete with(size:=length ds).
  - intros k hk;split;[apply X.edges_bound|apply X.edges_length;exact hk].
  - exact hl.
  - constructor;[exact(X.bounded ds g j hj)|constructor].
Qed.
Lemma ground_length : forall ds i target g,length target=length ds ->length(ground ds i target g)=length ds.
Proof.
  intros ds i target g hl;unfold ground;destruct(X.get(X.build ds)g)as[j|]eqn:hj;[|exact hl].
  destruct(i <? j)eqn:hi;[|exact hl].
  pose proof(ground_runs ds i target g j hl hj hi)as hr;unfold ground in hr;rewrite hj,hi in hr.
  rewrite(W.run_length _ _ _ _ _ hr);exact hl.
Qed.
Lemma grounds_length : forall gs ds i target,length target=length ds ->
  length(fold_left(ground ds i)gs target)=length ds.
Proof.
  induction gs;intros ds i target hl;cbn[fold_left];[exact hl|apply IHgs,ground_length;exact hl].
Qed.
Lemma record_length : forall ds i target d,length target=length ds ->length(record ds i target d)=length ds.
Proof.
  intros ds i target d hl;unfold record;destruct(SourceUsedConstants.operation d);[apply grounds_length|];exact hl.
Qed.
Theorem scan_length : forall records ds i target,length target=length ds ->length(scan ds i records target)=length ds.
Proof. induction records;intros ds i target hl;cbn[scan];[exact hl|apply IHrecords,record_length;exact hl]. Qed.
Theorem targets_length : forall ds,length(targets ds)=length ds.
Proof. intro ds;apply scan_length;induction(length ds);cbn;congruence. Qed.
Definition empty(target:W.Target):=forallb(fun slot=>match slot with None=>true|Some _=>false end)target.
Theorem empty_spec : forall target,empty target=true <->forall k,nth k target None=None.
Proof.
  induction target as[|t ts ih];cbn[empty forallb];[split;[intros _ [|k];reflexivity|intros;reflexivity]|].
  rewrite andb_true_iff;fold(empty ts);rewrite ih;split.
  - intros[ht hs][|k];[destruct t;[discriminate|reflexivity]|exact(hs k)].
  - intro h;split;[pose proof(h 0)as ht;destruct t;[discriminate|reflexivity]|intro k;exact(h(S k))].
Qed.
End SourceHoistTargets.
Print Assumptions SourceHoistTargets.ground_runs.
