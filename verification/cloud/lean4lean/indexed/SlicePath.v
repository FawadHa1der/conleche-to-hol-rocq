From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import SliceNames SliceRaw SliceDemand SlicePrune.
From Joint Require SliceGrow SliceFast AutoPrior.

(** Exact reachability in the first-visible call graph. Connected
    components disjoint from all request roots need not be acyclic. *)
Inductive reachable env rs : name->Prop :=
| root n : In n (needed rs) -> reachable env rs n
| edge n x : reachable env rs n -> In x (deps env n) -> reachable env rs x.

Lemma paths env rs xs wanted :
  (forall x,In x wanted -> reachable env rs x) ->
  forall x,In x (prune env xs wanted) -> reachable env rs x.
Proof.
  revert wanted. induction xs as [|y xs ih];intros wanted starts x mem;[contradiction|].
  cbn [prune] in mem. destruct (in_dec _ _ _) as [hot|cold].
  - apply in_app_or in mem as [prev|[<-|[]]];[|now apply starts].
    refine (ih _ _ x prev). intros z m. apply in_app_or in m as [old|next].
    + apply in_remove in old as [old _]. auto.
    + exact (edge (starts _ hot) next).
  - exact (ih _ starts x mem).
Qed.

Theorem graph f env rs ns a out :
  SliceFast.run f env rs=Some (ns,a,out) ->
  forall n, In n ns <-> reachable env rs n.
Proof.
  intro hit. pose proof (SliceFast.necessary hit) as (_ & shut & initial & _).
  intro n. split.
  - apply SliceFast.selected in hit as [_ [-> _]].
    apply paths. intros;now apply root.
  - intro reach. induction reach;[apply initial;assumption|eapply shut;eassumption].
Qed.

Theorem mandatory f env rs ns a out :
  SliceFast.run f env rs=Some (ns,a,out) ->
  forall n, reachable env rs n <->
    forall names b,AppendPickBatch.grammar names b env rs -> In n names.
Proof.
  intros yes n. rewrite <-(graph yes). split.
  - intros m names b shape. exact (@SliceFast.least_names f env rs ns a out yes names b shape n m).
  - intro every. apply SliceFast.selected in yes as [_ [_ ok]].
    apply AppendPickBatch.public in ok as [shape _]. exact (every ns a shape).
Qed.

Theorem equivalent f env rs ns a out :
  AutoPrior.auto f env rs=Some (ns,a,out) ->
  forall n,In n ns <-> reachable env rs n.
Proof.
  intro slow. destruct (proj2 (SliceFast.exact f env rs out)
    (proj1 (AutoPrior.exact f env rs out) (ex_intro _ ns (ex_intro _ a slow))))
    as (names & b & fast).
  destruct (SliceFast.reference fast) as (other & again & perm).
  rewrite slow in again. injection again as <- <-.
  intro n. rewrite <-(graph fast). split.
  - apply (Permutation.Permutation_in n (Permutation.Permutation_sym perm)).
  - apply (Permutation.Permutation_in n perm).
Qed.

Print Assumptions paths.
Print Assumptions graph.
Print Assumptions mandatory.
Print Assumptions equivalent.
