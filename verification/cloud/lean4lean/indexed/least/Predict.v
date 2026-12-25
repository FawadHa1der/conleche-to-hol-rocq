(** The checking costs and the evaluation costs of two admitted
    families can be computed from syntax alone. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView BottomSelf SeedTower
  ComposeData ComposeTable.
From Joint Require DLeafSimple DLeafMachine.
From Front Require Import HeadStep.
From Live Require Twins.
From Relay Require Graph GraphResult GraphTyped.
From Least Require Install InstallResult RouteInstall Route Compute Open.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition price G t x:=Nat.max 3 (Compute.need G (RouteInstall.applied_term t x)).
Definition reply G t x:=Compute.output G (RouteInstall.applied_term t x).

Lemma possible G t u : typed (DLeafSimple.compatible bit) G t u ->
  program (ctx G) (body t).
Proof.
  intro ty. exists (length G),bottom,t. split;[apply GraphResult.bindings|].
  split;[exact (DLeafMachine.scope ty)|reflexivity].
Qed.

Theorem applied u t G x live f ps :
  RouteInstall.installed u t live ->
  typed (DLeafSimple.compatible bit) [Twins.b] t u ->
  typed (DLeafSimple.compatible bit) G x Twins.b ->
  whnf f live ps (ctx G) (call Twins.c (body x))=
    if price G t x<=?f then Accept (reply G t x) else Decline OutOfFuel.
Proof.
  intros rows fn arg. pose proof (InstallResult.applied_type fn arg) as ty.
  rewrite (@RouteInstall.replace u t live (ctx G) ps x f [] [] rows (possible ty)).
  rewrite (@Compute.exact _ _ _ ty [] [] _ f (@GraphResult.bindings G)).
  unfold price,reply.
  destruct (Nat.leb_spec 3 f), (Nat.leb_spec (Compute.need G (RouteInstall.applied_term t x)) f),
    (Nat.leb_spec (Nat.max 3 (Compute.need G (RouteInstall.applied_term t x))) f);try lia;reflexivity.
Qed.

Theorem transaction u t G x f m y :
  (exists e,check_declarations f [] (Install.inputs u t)=Accept e /\
    check f e [] (ctx G) (call Twins.c (body x)) (paint u)=Accept tt /\
    whnf m e [] (ctx G) (call Twins.c (body x))=Accept y) <->
  Nat.max (Install.total u t) (InstallResult.price u G x)<=f /\
  typed (DLeafSimple.compatible bit) [Twins.b] t u /\
  typed (DLeafSimple.compatible bit) G x Twins.b /\
  price G t x<=m /\ y=reply G t x.
Proof.
  split.
  - intros (e&ok&q&out).
    destruct (proj1 (@InstallResult.checked u t G x f) (ex_intro _ e (conj ok q))) as (room&fn&arg).
    apply Install.public in ok as (_&_&->).
    rewrite (@applied u t G x _ m [] (RouteInstall.here u t) fn arg) in out.
    destruct (Nat.leb_spec (price G t x) m);[|discriminate]. injection out as <-. tauto.
  - intros (room&fn&arg&yes&->).
    destruct (proj2 (@InstallResult.checked u t G x f) (conj room (conj fn arg))) as (e&ok&q).
    exists e. split;[assumption|split;[assumption|]].
    apply Install.public in ok as (_&_&->).
    now rewrite (@applied u t G x _ m [] (RouteInstall.here u t) fn arg),(proj2 (Nat.leb_le _ _) yes).
Qed.

Theorem original u t q : Arrows.scoped 0 t -> Install.executes u t q ->
  forall f,whnf f (Install.rows u t) [] empty_context Least.Install.query=
    if Nat.max 3 (S (S (Compute.depth [] t)))<=?f
    then Accept (Compute.output [] t) else Decline OutOfFuel.
Proof.
  intros sc accepted f. apply Install.exact in accepted as [_ ty];[|exact sc].
  rewrite <- (Compute.closed ty). apply (@RouteInstall.shift u t f [] [] _ _ sc).
  intro k. exact (@Compute.exact [] t u ty [] [] empty_context k (@GraphResult.bindings [])).
Qed.

Definition fee k gs w G t:=Route.price k (pay (scores gs) w) (Compute.need G t).

Theorem graph k a gs G w t q : GraphTyped.executes k a gs G w t q ->
  forall ps f,whnf f (Graph.rows k a gs) ps (ctx G) (calls w (body t))=
    if (fee k gs w G t<=?f) && (pay (scores gs) w<?normal_whnf_rounds)
    then Accept (Compute.output G t) else Decline OutOfFuel.
Proof.
  rewrite GraphTyped.exact. intros (good&vis&_&ty) ps f.
  assert (pos:0<Compute.need G t) by (unfold Compute.need,Compute.fuel;pose proof
    (Open.price (Compute.depth G t) (body t));unfold Compute.depth in *;lia).
  apply (@Route.shift k a gs w (ctx G) ps t f [] [] _ _ good vis (possible ty) pos).
  intro l. exact (@Compute.exact G t a ty [] [] _ l (@GraphResult.bindings G)).
Qed.

Theorem policy k a gs G w t q : GraphTyped.executes k a gs G w t q ->
  forall mode ps f,whnf_method (checker_mode mode f (Graph.rows k a gs) ps) (ctx G)
    (calls w (body t))=
    if (fee k gs w G t<=?f) && (pay (scores gs) w<?whnf_round_limit mode)
    then Accept (Compute.output G t) else Decline OutOfFuel.
Proof.
  rewrite GraphTyped.exact. intros (good&vis&_&ty) mode ps f.
  assert (pos:0<Compute.need G t) by (unfold Compute.need,Compute.fuel;pose proof
    (Open.price (Compute.depth G t) (body t));unfold Compute.depth in *;lia).
  apply (@Route.transfer k a gs w (ctx G) ps t mode f [] [] _ _ good vis (possible ty) pos).
  intro l. exact (@Compute.exact G t a ty [] [] _ l (@GraphResult.bindings G)).
Qed.

Print Assumptions possible.
Print Assumptions applied.
Print Assumptions transaction.
Print Assumptions original.
Print Assumptions graph.
Print Assumptions policy.
