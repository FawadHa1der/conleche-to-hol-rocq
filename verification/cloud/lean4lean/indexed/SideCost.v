(** A strict three-round hierarchy at width four. The lower bound
    covers all first lists and all heights. Either orientation can
    supply the hard branch after the first list has been chosen. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount SideFamily SideGrid.
From Joint Require SideShrink SideMove SideTransfer SideTall SideAllowed SidePack
  SideWeight AtlasExact AtlasBounds PhaseExact Phases SignalCap MarkerSplit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma blank {A:Type} (g:A->bool) ps :
  (forall p,In p ps -> g p=false) -> length (filter g ps)=0.
Proof.
  intro none. destruct (filter g ps) as [|x xs] eqn:list;[reflexivity|].
  assert (hit:In x (filter g ps)) by (rewrite list;now left).
  apply filter_In in hit as [mem yes]. now rewrite (none _ mem) in yes.
Qed.

Lemma full b m y z t : 0<y -> 0<z ->
  cuts b [m;y;z;t]=0 /\ lost b [m;y;z;t]=0.
Proof.
  intros py pz. split;apply blank;intros p mem.
  - exact (proj1 (@SideTall.flat b m y z t p py pz mem)).
  - exact (proj2 (@SideTall.flat b m y z t p py pz mem)).
Qed.

Lemma finite m y z t :
  (forall b,cuts b [m;y;z;t]<=1) /\
  (SideAllowed.allowed [m;y;z;t] -> lost true [m;y;z;t]+lost false [m;y;z;t]<=2).
Proof.
  destruct (Nat.eq_dec y 0) as [y0|py],(Nat.eq_dec z 0) as [z0|pz].
  all: try solve [assert (f:=fun b=>@full b m y z t ltac:(lia) ltac:(lia));
    split;[intro b;rewrite (proj1 (f b));lia|intro;rewrite (proj2 (f true)),(proj2 (f false));lia]].
  all: destruct (@SideShrink.cover m y z t ltac:(lia)) as (f & safe & mem);
    destruct (SideGrid.read mem) as [one limit];split.
  all: try solve [intro b;rewrite (proj1 (@SideMove.move _ _ b safe));apply one].
  all: intro ok;rewrite (proj2 (@SideMove.move _ _ true safe)),(proj2 (@SideMove.move _ _ false safe));
    apply limit;exact (@SideMove.ok_move m y z t f safe ok).
Qed.

Theorem capacity x : (forall b,cuts b x<=1) /\
  (SideAllowed.allowed x -> lost true x+lost false x<=2).
Proof.
  pose proof (finite (nth 0 x 0) (nth 1 x 0) (nth 2 x 0) (nth 3 x 0)) as [one limit].
  split.
  - intro b. rewrite (proj1 (@SideMove.reduce x b)). apply one.
  - intro ok. rewrite (proj2 (@SideMove.reduce x true)),(proj2 (@SideMove.reduce x false)).
    exact (limit ok).
Qed.

Theorem lower D n H : 6<=D -> Phases.two 1 2 D n H -> 14<=n.
Proof.
  intros deep (xs & ys & read & _ & room & ok).
  destruct (le_dec n 13) as [small|enough];[|lia].
  pose proof (@SideAllowed.first D n xs ys read deep small (fun rs=>proj1 (room rs)) ok) as good.
  apply (@SideWeight.fourteen D H n (fun u=>depth u<=D) xs ys read SideAllowed.allowed
    base pairs deep (fun u e=>Nat.eq_le_incl _ _ e) room ok good count classify).
  - intros b x _. exact (proj1 (capacity x) b).
  - intros x admissible. exact (proj2 (capacity x) admissible).
Qed.

Theorem rectangle D n H (P:VLevel->Prop) : 6<=D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (PhaseExact.two 1 2 P n H <-> 14<=n /\ S (S D)<=H).
Proof.
  intros deep inc cap. destruct (@PhaseExact.bounds 1 2 D n H P ltac:(lia) ltac:(lia)
    ltac:(change (4<D);lia) inc cap) as [_ [necessary sufficient]].
  split;[intro ok;split|exact sufficient].
  - rewrite (@PhaseExact.twice 1 2 D n H P inc cap) in ok. exact (@lower D n H deep ok).
  - exact (proj2 (necessary ok)).
Qed.

Theorem hierarchy D n H (P:VLevel->Prop) : 6<=D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (AtlasExact.lists 1 2 P n H <-> 29<=n /\ S (S D)<=H) /\
  (PhaseExact.two 1 2 P n H <-> 14<=n /\ S (S D)<=H) /\
  (PhaseExact.three 1 2 P n H <-> 13<=n /\ S (S D)<=H) /\
  (AtlasExact.trees 1 2 P n H <-> 13<=n /\ S (S D)<=H).
Proof.
  intros deep inc cap. destruct (@AtlasExact.spectrum 1 2 D n H P inc cap) as [fixed adaptive].
  destruct (@PhaseExact.budgets 1 2 D ltac:(lia) ltac:(lia) ltac:(change (4<D);lia)) as [bill ht].
  rewrite bill,ht in adaptive. rewrite ht in fixed. unfold AtlasBounds.cost in fixed.
  rewrite (proj2 (Nat.leb_gt D (width 1 2)) ltac:(change (4<D);lia)),
    (proj2 (Nat.eqb_neq D (S (width 1 2))) ltac:(change (D<>5);lia)) in fixed.
  split;[exact fixed|]. split;[exact (@rectangle D n H P deep inc cap)|].
  split;[|exact adaptive]. exact (proj1 (@PhaseExact.bounds 1 2 D n H P ltac:(lia)
    ltac:(lia) ltac:(change (4<D);lia) inc cap)).
Qed.

Print Assumptions blank.
Print Assumptions full.
Print Assumptions finite.
Print Assumptions capacity.
Print Assumptions lower.
Print Assumptions rectangle.
Print Assumptions hierarchy.
