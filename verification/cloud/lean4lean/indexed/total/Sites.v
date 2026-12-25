(** Saturate once. Recompute the budget after environment extension. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposePublic.
From Front Require Import HeadDecide.
From Live Require Needed Boundaries.
From Peel Require Hidden Lookup Strip Family.
From Slots Require Import Implement.
From Slots Require Compile Envelope.
From Zeta Require Import Enumerate JointTest.
From Zeta Require Rows FourRows Small Lower Ternary LetTyped Sweep LetGraph.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

From Joint Require Import ArrowMachine WeakHead.
From Front Require Import HeadScan HeadStep.
From Live Require Twins.
From Zeta Require Trade Plan Oracle Extension Alias Hierarchy.
From Total Require Grade Complete.

Definition evaluate fuel env:=Plan.evaluate (Complete.budget env) fuel env.

Theorem admitted k rs env fuel ps g w x :
  check_declarations k [] rs=Accept env ->
  evaluate fuel env ps g w x=whnf fuel env ps g (wrap w x).
Proof. apply Plan.admitted. Qed.

Theorem stable f rs env w k ps g x ty h more out :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  check_declarations h env more=Accept out ->
  Complete.probe env w=Complete.probe out w.
Proof.
  intros batch query ok.
  pose (l:=Complete.budget env + Complete.budget out).
  pose proof (@Extension.run l f rs env w k ps g x ty h more out batch query ok) as eq.
  rewrite !Complete.fixed in eq by (unfold l;lia). exact eq.
Qed.

Theorem checked f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  Complete.probe env w<>None ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx t,program ctx (body t) ->
    whnf fuel env us ctx (wrap w (body t))=whnf fuel out vs ctx (wrap w (body t)).
Proof. exact (@Extension.checked (Complete.budget env) f rs env w k ps g x ty). Qed.

Lemma aliases k y :
  Grade.grade [] (Alias.stack k y)=k+Grade.grade [] y /\
  Grade.weight (Alias.stack k y)=k+Grade.weight y.
Proof.
  induction k as [|k [paid size]];[now split|].
  change (S (Grade.grade [] (Alias.stack k y))=S (k+Grade.grade [] y) /\
          S (Grade.weight (Alias.stack k y)+0)=S (k+Grade.weight y)). lia.
Qed.

Theorem tight k :
  Complete.budget (Alias.plain_site k)=S k /\
  Complete.budget (Alias.double_site k)=S k /\
  Grade.weight (Alias.stack k Hierarchy.left_body)=S k /\
  Grade.weight (Alias.stack k Hierarchy.right_body)=S k.
Proof.
  change (Nat.max 0 (Nat.max (Grade.grade [] (Alias.stack k Hierarchy.left_body)) 0)=S k /\
          Nat.max 0 (Nat.max (Grade.grade [] (Alias.stack k Hierarchy.right_body)) 0)=S k /\
          Grade.weight (Alias.stack k Hierarchy.left_body)=S k /\
          Grade.weight (Alias.stack k Hierarchy.right_body)=S k).
  destruct (aliases k Hierarchy.left_body) as [a b].
  destruct (aliases k Hierarchy.right_body) as [c d]. rewrite a,b,c,d.
  change (Nat.max 0 (Nat.max (k+1) 0)=S k /\ Nat.max 0 (Nat.max (k+1) 0)=S k /\
          k+1=S k /\ k+1=S k). lia.
Qed.

Definition source k n c xs :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    Envelope.operands (Complete.table env)<=c /\
    narrow k n (Complete.table env) /\ queries (Complete.table env) xs.

Theorem spectrum k n c xs : (forall d,In d xs -> 0<d) ->
  (source k n c xs <-> run k n c xs=true).
Proof.
  intro pos. split.
  - intros (f & rs & env & all).
    apply (@Trade.public (Complete.budget env) k n c xs pos).
    now exists f,rs,env.
  - intro yes. apply typed_run in yes as (gs & good & bill & [size width] & all).
    exists 2,(Hidden.inputs (D (leaf 0)) gs),(Hidden.rows (D (leaf 0)) gs).
    unfold Complete.table. rewrite Trade.unchanged.
    split;[apply Hidden.public;[assumption|apply ComposePublic.cheap]|].
    split;[now rewrite Envelope.charge|]. split;[|now apply reads].
    split;[now rewrite Hidden.size|now apply widths].
Qed.

Theorem frontier k n :
  source k n 40 targets <-> Trade.region k n.
Proof.
  rewrite (@spectrum k n 40 targets Boundaries.positive),<-typed_run. apply Trade.optimal.
Qed.

Print Assumptions admitted.
Print Assumptions stable.
Print Assumptions checked.
Print Assumptions aliases.
Print Assumptions tight.
Print Assumptions spectrum.
Print Assumptions frontier.
