(** A pair probe. At fuel k+11 the last bit can be hidden even
    when its penultimate right turn is detected. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.
From Joint Require Import ShapePad.
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.
From Joint Require Import PairTrace.

Lemma pair_iff k z w : length z=k -> length w=k+2 ->
  (key k (z++[true;true]) = key k w <-> exists b, w=z++[true;b]).
Proof.
  intros len sz. rewrite suffix by assumption. split.
  - destruct (@split_word k w sz) as [s [a [b [size ->]]]].
    rewrite suffix by assumption. intro eq.
    assert (prefix : z=s).
    { apply (f_equal (firstn k)) in eq.
      rewrite !firstn_app,len,size,Nat.sub_diag in eq.
      rewrite !firstn_all2 in eq by lia. cbn [firstn] in eq.
      rewrite !app_nil_r,firstn_all2 in eq by lia. assumption. }
    subst s. apply app_inv_head in eq. exists b. destruct a;congruence.
  - intros [b ->]. rewrite suffix by assumption. reflexivity.
Qed.

Lemma climb p z b :
  length z+9 <= cmp p (z++[true;b]) (inside p (z++[true;true])) true.
Proof.
  induction z as [|[] z ih].
  - unfold cmp,inside. cbn [length app turns ShapeCross.fee ShapeCross.same Bool.eqb]. lia.
  - unfold cmp,inside in *. cbn [app length turns ShapeCross.fee ShapeCross.same Bool.eqb]. lia.
  - unfold cmp,inside in *. cbn [app length turns ShapeCross.fee].
    destruct (ShapeCross.same _ _ _ _);lia.
Qed.

Lemma long p z b :
  length z+10 < ShapeCross.fee (hide p (z++[true;b])) (hide p (z++[true;true])) 0 true true.
Proof.
  pose proof (climb p z b). unfold cmp,inside in *. unfold hide,code.
  cbn [ShapeCross.fee ShapeCross.same Bool.eqb]. destruct (ShapeCross.same _ _ _ _);lia.
Qed.

Lemma cost_at p k w u d : p <= 27 -> length w=k+2 ->
  (k+11 < ShapeMixed.fee (hide p w) u 0 true true d <->
   k+10 < ShapeCross.fee (hide p w) u 0 true d).
Proof.
  intros pad len. unfold ShapeMixed.fee,ShapeTarget.charge,hide.
  cbn [Bool.eqb]. rewrite inference_fee,length_app,repeat_length.
  rewrite (proj2 (proj2 (proj2 (parameters (w++repeat false p))))). lia.
Qed.

Theorem probe_short p k z w : p <= 27 -> length z=k -> length w=k+2 ->
  (reply_at p w opaque (hide p (z++[true;true])) true (k+11) = Decline OutOfFuel <->
   exists b, w=z++[true;b]).
Proof.
  intros pad len sz. unfold reply_at. rewrite ShapeMixAdmit.admission by discriminate.
  set (u:=hide p (z++[true;true])).
  assert (cut : (Nat.max (barrier opaque u) (ShapeMixed.fee (hide p w) u 0 true true true) <=? k+11) = false <->
     k+10 < ShapeCross.fee (hide p w) u 0 true true).
  { rewrite Nat.leb_gt,<- (@cost_at p k w u true pad sz). cbn [barrier]. lia. }
  unfold budget. split.
  - destruct (_ <=? _) eqn:e.
    + destruct (ShapeMixed.matches _ _ _ _ _);discriminate.
    + intros _. pose proof (proj1 cut eq_refl) as above.
      pose proof (@locate p k w u true sz above) as hit.
      assert (n : length (z++[true;true])=k+2) by (rewrite length_app,len;reflexivity).
      unfold u in hit. rewrite <-n,decode_hide in hit.
      apply (proj1 (@pair_iff k z w len sz)). exact hit.
  - intros [b ->]. rewrite (proj2 cut);[reflexivity|].
    rewrite <-len. exact (long p z b).
Qed.

Theorem probe k z w : length z=k -> length w=k+2 ->
  (reply_at 27 w opaque (hide 27 (z++[true;true])) true (k+11) = Decline OutOfFuel <->
   exists b, w=z++[true;b]).
Proof. apply probe_short. lia. Qed.

Print Assumptions pair_iff.
Print Assumptions climb.
Print Assumptions long.
Print Assumptions cost_at.
Print Assumptions probe_short.
Print Assumptions probe.
