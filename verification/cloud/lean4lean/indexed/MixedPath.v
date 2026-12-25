(** Roots come from both the requested bodies and the query itself.
    Keep only names outside the batch. Dependencies follow the first
    visible row of the original table, so an assumption ends a path
    even if a definition with the same name lies behind it. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import SliceDemand SlicePrune.
From Joint Require MixedOld MixedNew MixedShape MixedPrune MixedFast NeutralRaw.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition roots rs (targets:list name) :=
  filter (outside (map NeutralRaw.title rs)) (flat_map uses rs++targets).

Inductive reachable env rs targets : name->Prop :=
| root n : In n (roots rs targets) -> reachable env rs targets n
| edge n x : reachable env rs targets n -> In x (deps env n) ->
    reachable env rs targets x.

Lemma terminal env n d : find_decl n env=Some d -> decl_value d=None -> deps env n=[].
Proof.
  intros get absent. unfold deps. rewrite get.
  destruct d as [key ps ty body kind hint]. cbn [decl_value] in absent. now subst body.
Qed.

Lemma boundary rs targets :
  MixedPrune.demand (map MixedNew.project rs) targets=roots rs targets.
Proof.
  unfold MixedPrune.demand,roots.
  now rewrite MixedNew.needed,MixedNew.titles,filter_app.
Qed.

Lemma paths env rs targets xs wanted :
  (forall x,In x wanted -> reachable env rs targets x) ->
  forall x,In x (prune (MixedOld.project env) xs wanted) -> reachable env rs targets x.
Proof.
  revert wanted. induction xs as [|y xs ih];intros wanted starts x mem;[contradiction|].
  cbn [prune] in mem. destruct (in_dec _ _ _) as [hot|cold].
  - apply in_app_or in mem as [prev|[<-|[]]];[|now apply starts].
    refine (ih _ _ x prev). intros z m. apply in_app_or in m as [old|next].
    + apply in_remove in old as [old _]. auto.
    + rewrite MixedShape.deps in next. exact (edge (starts _ hot) next).
  - exact (ih _ starts x mem).
Qed.

Lemma required p a env rs targets : MixedFast.form p a env rs targets ->
  forall n,reachable env rs targets n -> In n p.
Proof.
  intro form. apply MixedFast.project in form as [_ ok].
  destruct (MixedPrune.required ok) as [shut initial].
  rewrite boundary in initial.
  intros n reach. induction reach as [n start|n x path seen step].
  - exact (initial n start).
  - apply (shut n seen x). now rewrite MixedShape.deps.
Qed.

Theorem graph env rs targets f p a w out :
  MixedFast.run env rs targets f=Some (p,a,w,out) ->
  forall n,In n p <-> reachable env rs targets n.
Proof.
  intros hit n. split.
  - apply MixedFast.selected in hit as [_ [-> _]].
    unfold MixedFast.prior,MixedPrune.select. rewrite boundary.
    apply paths. intros;now apply root.
  - exact (@required p a env rs targets (proj1 (MixedFast.sound hit)) n).
Qed.

Theorem mandatory env rs targets f p a w out :
  MixedFast.run env rs targets f=Some (p,a,w,out) ->
  forall n,reachable env rs targets n <->
    forall q b,MixedFast.form q b env rs targets -> In n q.
Proof.
  intros hit n. split.
  - intros path q b form. exact (@required q b env rs targets form n path).
  - intro every. apply (proj1 (graph hit n)). exact (every p a (proj1 (MixedFast.sound hit))).
Qed.

Print Assumptions terminal.
Print Assumptions boundary.
Print Assumptions paths.
Print Assumptions required.
Print Assumptions graph.
Print Assumptions mandatory.
