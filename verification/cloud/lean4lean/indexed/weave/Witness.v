(** A common closed identity probe, and two distinct responses to a
    free replacement. The delayed outer body has the same normal form. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple BottomRawInfer.
From Least Require Compute Resolve DomainRun.
From Weave Require Pair PairCert Prefix Frame FrameCost FrameShift Run.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition atom:=leaf 0.
Definition b:=arr atom atom.
Definition op:=arr b b.
Definition id:=lam atom (var 0).
Definition xs:=[id].
Definition keep:=lam b (var 1).
Definition drop:=lam b id.
Definition test:=Frame.frame xs.
Definition delay:=Arrows.app (Arrows.app (lam b (var 1)) id) id.

Lemma closed : Frame.closed xs.
Proof. constructor;[cbn;lia|constructor]. Qed.

Lemma typed : derives [] id b.
Proof. apply introT,Arrows.lookup. reflexivity. Qed.

Lemma inner t : t=keep \/ t=drop -> derives [b] t op.
Proof. intros [-> | ->];repeat apply introT;apply Arrows.lookup;reflexivity. Qed.

Lemma outer r : r=test \/ r=delay -> derives [op] r b.
Proof.
  intros [-> | ->];apply (@elimT _ _ b);try (apply introT,Arrows.lookup;reflexivity).
  - apply Arrows.lookup. reflexivity.
  - apply (@elimT _ _ b);apply introT,Arrows.lookup;reflexivity.
Qed.

Theorem price t r f : t=keep \/ t=drop -> r=test \/ r=delay ->
  (Pair.executes b op b t r [] id f <-> 2<=f).
Proof.
  intros it rt. rewrite PairCert.exact.
  assert (cost:Pair.charge b op b t r [] id=2) by
    (destruct it as [-> | ->],rt as [-> | ->];vm_compute;reflexivity).
  rewrite cost. split;[tauto|intro le]. exact (conj le (conj (inner it) (conj (outer rt) typed))).
Qed.

Theorem result r : r=test \/ r=delay -> Compute.output [op] r=body (Frame.frame xs).
Proof. intros [-> | ->];vm_compute;reflexivity. Qed.

Theorem delay_cost : Prefix.ticks op test=0 /\ Prefix.ticks op delay=1.
Proof. vm_compute. auto. Qed.

Theorem residual t : t=keep \/ t=drop ->
  Compute.need [] (FrameCost.term b t id xs)=2 /\ Compute.output [] (FrameCost.term b t id xs)=body id.
Proof. intros [-> | ->];vm_compute;auto. Qed.

Theorem inline t r : t=keep \/ t=drop -> r=test \/ r=delay ->
  Compute.need [] (PairCert.inline b op t r id)=Prefix.ticks op r+3 /\
  Compute.output [] (PairCert.inline b op t r id)=body id.
Proof.
  intros it rt. destruct (@FrameShift.pair [] b op b t r id xs (inner it) (outer rt) typed
    closed (result rt)) as [n y]. rewrite n,y. destruct (residual it) as [m z]. rewrite m,z. split;[lia|reflexivity].
Qed.

Theorem separate :
  Resolve.constant (Compute.output [b] keep)=true /\
  Resolve.constant (Compute.output [b] drop)=true /\
  Compute.output [b] (Frame.feed keep xs)=EBVar 0 /\
  Compute.output [b] (Frame.feed drop xs)=body id.
Proof. vm_compute. repeat split. Qed.

(** Replacing the pending application with a literal lambda in
    FrameShift.price would overcharge by one, despite well-typing. *)
Definition direct:=lam b (var 0).
Theorem fusion :
  derives [] direct op /\ derives [] (DomainRun.applied op delay direct) b /\
  Compute.need [] (DomainRun.applied op delay direct)=3 /\
  S (Prefix.ticks op delay+Compute.need [] (Frame.feed direct xs))=4.
Proof.
  assert (ty:derives [] direct op) by (apply introT,Arrows.lookup;reflexivity).
  split;[exact ty|]. split.
  - apply (@elimT _ _ op);[apply introT;exact (@outer delay (or_intror eq_refl))|exact ty].
  - vm_compute. auto.
Qed.

Definition selected (t p:tm tree):=match t with lam _ (var _) => p | _ => id end.

Theorem raw t r p ps g f : t=keep \/ t=drop -> r=test \/ r=delay -> Arrows.scoped 0 p ->
  whnf f (Pair.rows b op b t r) ps g (Pair.query p)=
    if Prefix.ticks op r+3<=?f then core (Nat.pred f) [] [] g (body (selected t p))
    else Decline OutOfFuel.
Proof.
  intros it rt sc.
  assert (pg:program g (body (FrameCost.term b t p xs))).
  { exists 0,bottom,(FrameCost.term b t p xs). split;[intros i lt;lia|]. split;[|reflexivity].
    apply Frame.scope;[split;[destruct it as [-> | ->];cbn;lia|assumption]|exact closed]. }
  rewrite (@Run.public b op b t r _ ps g p xs (Pair.installed b op b t r)
    (outer rt) closed (result rt) pg f [] []).
  destruct (Nat.leb_spec (Prefix.ticks op r+3) f);[|reflexivity].
  destruct f as [|f];[lia|]. rewrite public_core by (assumption || apply BottomRawInfer.support).
  refine (eq_trans (@apply_batch [] [] g NameAnon BDefault (paint b) (body t)
    (body p) [body id] f) _). destruct it as [-> | ->];reflexivity.
Qed.

Theorem whnf_id t r ps g f : t=keep \/ t=drop -> r=test \/ r=delay ->
  whnf f (Pair.rows b op b t r) ps g (Pair.query id)=
    if Prefix.ticks op r+3<=?f then Accept (body id) else Decline OutOfFuel.
Proof.
  intros it rt. rewrite (@raw t r id ps g f it rt ltac:(cbn;lia)).
  destruct (Nat.leb_spec (Prefix.ticks op r+3) f);[|reflexivity].
  destruct f as [|[|f]];try lia. destruct it as [-> | ->];reflexivity.
Qed.

Print Assumptions closed.
Print Assumptions typed.
Print Assumptions inner.
Print Assumptions outer.
Print Assumptions price.
Print Assumptions result.
Print Assumptions delay_cost.
Print Assumptions residual.
Print Assumptions inline.
Print Assumptions separate.
Print Assumptions fusion.
Print Assumptions raw.
Print Assumptions whnf_id.
