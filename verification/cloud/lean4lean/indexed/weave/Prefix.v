(** A pure open program represents the outer body. Its entire beta
    trace is valid after substitution of an application. In particular
    every pending named call is an application, even if its eventual
    value is a lambda. A batch cannot consume that future lambda. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView.
From Joint Require PolicyCore Reopen DLeafSimple DLeafMachine BottomRawInfer.
From Beta Require Batch.
From Relay Require GraphResult.
From Least Require Compute Domain Open.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive trace : nat -> expr -> expr -> Prop :=
| done y : quiet y -> trace 0 y y
| step k n bi a b x xs y :
    trace k (core_beta (ELam n bi a b) (x::xs)) y ->
    trace (S k) (core_apps (ELam n bi a b) (x::xs)) y.

Lemma endp k e y : trace k e y -> quiet y.
Proof. now induction 1. Qed.

Lemma consume g env ps f e y : program g e -> core f env ps g e=Accept y ->
  exists k,trace k e y.
Proof.
  induction f as [|f ih] in e|-*;[discriminate|].
  intros pg run. destruct pg as (d&p&t&sg&sc&->).
  destruct (@shape p t d sc []) as [(i&xs&lt&sp)|(n&bi&a&b&xs&sp)];
    pose proof (Reopen.spine_rebuild sp) as back;cbn [core_apps fold_left] in back.
  - change (fold_left EApp xs (EBVar i)=emit p t) in back.
    change (core_apps (EBVar i) xs=emit p t) in back.
    rewrite <-back in run. destruct (sg _ lt) as (A&slot).
    destruct xs as [|x xs].
    + change (core (S f) env ps g (EBVar i)=Accept y) in run.
      rewrite (@core_var env ps g i A f slot) in run. injection run as <-.
      exists 0. rewrite <-back. constructor. right. exists i,[]. reflexivity.
    + rewrite (@core_neutral env ps g i A x xs f slot) in run.
      destruct f;[discriminate|]. injection run as <-. exists 0. rewrite <-back.
      constructor. right. exists i,(x::xs). now rewrite Batch.spine,app_nil_r.
  - change (core_apps (ELam n bi a b) xs=emit p t) in back.
    rewrite <-back in run|-*. destruct xs as [|x xs].
    + injection run as <-. exists 0. constructor. left. now exists n,bi,a,b.
    + rewrite apply_batch in run.
      destruct (@ArrowReader.batch n bi a b x xs) as (v&one&more).
      assert (pg:program g (core_apps (ELam n bi a b) (x::xs))) by
        (rewrite back;now exists d,p,t).
      destruct (ih _ (progress_scope pg (VRTC_head one more)) run) as [k tr].
      exists (S k). now constructor.
Qed.

Lemma path k e y : trace k e y -> VRTClosure raw e y.
Proof.
  induction 1 as [y endp|k n bi a b x xs y tr ih];[exact VRTC_rfl|].
  destruct (@ArrowReader.batch n bi a b x xs) as (v&one&many).
  exact (VRTC_head one (VRTC_trans many ih)).
Qed.

Lemma collect f x h args vs :
  instantiate (core_beta_collect h args vs) (EApp f x)=
  core_beta_collect (Syntax.subst (length vs) (EApp f x) h)
    (map (Syntax.subst 0 (EApp f x)) args) (map (Syntax.subst 0 (EApp f x)) vs).
Proof.
  induction args as [|a args ih] in h,vs|-*.
  - rewrite !Batch.finish. apply Batch.opening.
  - destruct h.
    all: try solve [exact (ih h2 (a::vs))].
    all: cbn [map]; rewrite Batch.neutral by reflexivity;
      unfold instantiate at 1;rewrite Batch.apps;
      pose proof (@Batch.opening (EApp f x) vs) as commute;unfold instantiate in commute;
      rewrite commute; symmetry;apply Batch.neutral;try reflexivity.
    cbn [Syntax.subst]. destruct (n=?length vs);[destruct vs|];reflexivity.
Qed.

Lemma raw_local mode env ps g k e y : trace k e y -> forall f,
  PolicyCore.local mode f env ps g e=PolicyCore.local mode (f-k) env ps g y.
Proof.
  induction 1 as [z q|k n bi a b x xs y h ih];intro f.
  - now rewrite Nat.sub_0_r.
  - destruct f;[reflexivity|]. rewrite PolicyCore.apply_batch. apply ih.
Qed.

Lemma plug mode env ps g u v k e y : trace k e y -> forall f,
  PolicyCore.local mode f env ps g (instantiate e (EApp u v))=
    PolicyCore.local mode (f-k) env ps g (instantiate y (EApp u v)).
Proof.
  induction 1 as [z q|k n bi a b x xs y h ih];intro f.
  - now rewrite Nat.sub_0_r.
  - destruct f;[reflexivity|]. replace (S f-S k) with (f-k) by reflexivity. rewrite <-(ih f).
    unfold core_beta. rewrite collect. unfold instantiate at 1.
    rewrite Batch.apps. cbn [Syntax.subst map]. apply PolicyCore.apply_batch.
Qed.

Definition fee e:=match e with EApp _ _=>2 | _=>1 end.

Lemma terminal g e : program g e -> quiet e ->
  forall env ps f,core f env ps g e=if fee e<=?f then Accept e else Decline OutOfFuel.
Proof.
  intros pg [(n&bi&a&b&->)|(i&xs&sp)] env ps f;[now destruct f|].
  pose proof (Reopen.spine_rebuild sp) as back.
  change (core_apps (EBVar i) xs=e) in back. rewrite <-back in pg|-*.
  destruct (@Open.binding g i xs pg) as (A&slot).
  destruct f as [|f];[unfold fee;destruct (core_apps _ _);reflexivity|].
  destruct xs as [|x xs];[exact (@core_var env ps g i A f slot)|].
  rewrite (@core_neutral env ps g i A x xs f slot).
  destruct (Batch.nonempty (EBVar i) x xs) as (l&r&->). now destruct f.
Qed.

Lemma price g e k y : program g e -> trace k e y ->
  forall env ps f,core f env ps g e=
    if k+fee y<=?f then Accept y else Decline OutOfFuel.
Proof.
  intros pg tr env ps f.
  change (core f env ps g e) with (PolicyCore.local NormalReduction f env ps g e).
  rewrite (@raw_local NormalReduction env ps g k e y tr f).
  change (PolicyCore.local _ _ _ _ _ _) with (core (f-k) env ps g y).
  rewrite (@terminal g y (progress_scope pg (path tr)) (endp tr)).
  assert (pos:0<fee y) by (destruct y;cbn [fee];lia).
  destruct (Nat.leb_spec (fee y) (f-k)),(Nat.leb_spec (k+fee y) f);try lia;reflexivity.
Qed.

Definition result b r:=Compute.output [b] r.
Definition ticks b r:=Compute.need [b] r-fee (result b r).

Theorem typed b r d : Arrows.typed (DLeafSimple.compatible bit) [b] r d ->
  trace (ticks b r) (body r) (result b r).
Proof.
  intro ty. set (g:=ctx [b]). set (N:=Compute.need [b] r).
  assert (pg:program g (body r)) by
    (exists 1,bottom,r;exact (conj (@GraphResult.bindings [b]) (conj (DLeafMachine.scope ty) eq_refl))).
  assert (run:forall f,core f [] [] g (body r)=
    if N<=?f then Accept (result b r) else Decline OutOfFuel).
  { intro f. rewrite <-(@public_core [] [] g f _ pg (BottomRawInfer.support _ _)).
    exact (@Compute.exact _ _ _ ty [] [] g f (@GraphResult.bindings [b])). }
  pose proof (run N) as yes. rewrite Nat.leb_refl in yes.
  destruct (@consume g [] [] N _ _ pg yes) as [k tr].
  assert (eq:N=k+fee (result b r)).
  { set (M:=k+fee (result b r)). pose proof (@price g _ _ _ pg tr [] [] M) as eq.
    fold M in eq. rewrite Nat.leb_refl,run in eq.
    rewrite (@price g _ _ _ pg tr) in yes. fold M in yes|-*.
    destruct (Nat.leb_spec N M),(Nat.leb_spec M N);try discriminate;lia. }
  unfold ticks. fold N. rewrite eq,Nat.add_sub. exact tr.
Qed.

Print Assumptions endp.
Print Assumptions consume.
Print Assumptions path.
Print Assumptions collect.
Print Assumptions raw_local.
Print Assumptions plug.
Print Assumptions terminal.
Print Assumptions price.
Print Assumptions typed.
