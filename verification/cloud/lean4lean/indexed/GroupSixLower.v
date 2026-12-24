(** Any continuation after a majority response must still identify
    at least 33 candidates. Five remaining binary answers cannot. *)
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
From Joint Require Import GroupTrace.
From Joint Require GroupLower GroupUpper GroupProbe PairMask PairTrace PairUpper.
From Joint Require Import GroupBinary.
From Joint Require Import GroupUniform.
From Joint Require Import GroupPartition.
From Joint Require GroupOptimum GroupBatch.
From Joint Require Import GroupSkew.
From Joint Require GroupSixUpper.

Lemma majority p u d f : 9<=f ->
  exists b w, length w=5 /\
    ((forall z, block b w z -> comparison p z u d<Nat.min f 12) \/
     (forall z, block b w z -> f<=comparison p z u d)).
Proof.
  intro nine. destruct u as [|[|a b] [|x y]];destruct d;
    try (exists false,(repeat false 5);split;[reflexivity|];
      unfold comparison,hide,code;cbn [ShapeCross.fee ShapeCross.same Bool.eqb right_depth];
      destruct (le_dec f 9);[first [left;intros;lia|right;intros;lia]|left;intros;lia]).
  destruct (le_dec 10 f) as [ten|small].
  - destruct (@inner_split p x f ten) as [b [w [len [low|high]]]].
    + exists b,w. split;[assumption|left]. intros z ok. rewrite outside. specialize (low z ok). lia.
    + exists b,w. split;[assumption|right]. intros z ok. rewrite outside. specialize (high z ok). lia.
  - exists false,(repeat false 5). split;[reflexivity|right].
    intros z ok. rewrite outside. lia.
Qed.

Lemma unbalanced p s u d f : skew (fun w => reply_at p w s u d f).
Proof.
  assert (cases : s=assumption \/ s<>assumption) by (destruct s;[left|right|right|right];congruence).
  destruct cases as [->|body];[apply constant;reflexivity|].
  destruct (le_dec (Nat.max (barrier s u) (floor p 6)) f) as [ok|no].
  2: { apply constant. intros w v lw lv. unfold reply_at.
       rewrite !ShapeMixAdmit.admission by assumption.
       unfold budget. rewrite !cost,lw,lv.
       assert (stop : forall z, (Nat.max (barrier s u) (Nat.max (floor p 6) z) <=? f) = false)
         by (intro; apply Nat.leb_gt;lia).
       now rewrite !stop. }
  assert (nine : 9<=f) by (unfold floor in ok;lia).
  destruct (@majority p u d f nine) as [b [w [len split]]].
  enough (all : exists r, forall z, block b w z -> reply_at p z s u d f=r).
  { destruct all as [r all]. exists b,w. split;[assumption|].
    intros v l. transitivity r;[|symmetry];apply all;unfold block;cbn [length];eauto. }
  destruct split as [low|high].
  - exists (Reject TypeMismatch). intros z belongs.
    pose proof (proj1 belongs) as size. specialize (low _ belongs).
    unfold reply_at. rewrite ShapeMixAdmit.admission by assumption.
    unfold budget. rewrite cost,size.
    rewrite (proj2 (Nat.leb_le (Nat.max (barrier s u) (Nat.max (floor p 6) (S (comparison p z u d)))) f) ltac:(lia)).
    destruct (ShapeMixed.matches _ _ _ _ _) eqn:test;[|reflexivity].
    apply hit in test as [ex _]. rewrite cost,size in ex. unfold floor,limit in *. lia.
  - exists (Decline OutOfFuel). intros z belongs. specialize (high _ belongs).
    unfold reply_at. rewrite ShapeMixAdmit.admission by assumption.
    unfold budget. rewrite cost. destruct (_ <=? _) eqn:e;[apply Nat.leb_le in e;lia|reflexivity].
Qed.

Print Assumptions majority.
Print Assumptions unbalanced.

Theorem lower p m (t:strategy m) : solves_at p 6 t -> 7<=m.
Proof.
  intro ok. destruct t as [x|m s u d f cont].
  - pose proof (GroupBinary.linear ok). lia.
  - destruct (unbalanced p s u d f) as [b [w [len eq]]].
    pose (ans:=reply_at p (negb b::w) s u d f).
    destruct (GroupBinary.capacity p 6 (cont ans)) as [ws [size inclout]].
    set (zs := (negb b :: w) :: map (cons b) (words 5)).
    assert (nd : NoDup zs).
    { constructor.
      - intro h. apply in_map_iff in h as [v [bad _]]. destruct b;discriminate.
      - apply GroupLower.distinct_bit.
        pose proof (@ShapeHistoryWords.separate _ 5 (@id (list bool)) (fun _ _ h=>h)) as H.
        now rewrite map_id in H. }
    assert (sub : incl zs ws).
    { intros z mem. assert (same:length z=6 /\ reply_at p z s u d f=ans).
      { destruct mem as [<-|hit];[split;[cbn [length];lia|reflexivity]|].
        apply in_map_iff in hit as [v [<- member]]. apply ShapeHistoryWords.coverage in member.
        split;[cbn [length];lia|apply eq,member]. }
      destruct same as [sz same]. specialize (ok z sz). cbn [execute] in ok.
      rewrite same in ok. rewrite <-ok. apply inclout,sz. }
    pose proof (NoDup_incl_length nd sub) as hi.
    change (S (length (map (cons b) (words 5))) <= length ws) in hi.
    rewrite length_map,ShapeHistoryWords.count,size in hi.
    destruct (le_dec 6 m);[lia|].
    pose proof (Nat.pow_le_mono_r 2 m 5 ltac:(lia)). lia.
Qed.

Theorem optimal p m : p<=23 ->
  ((exists t:strategy m, solves_at p 6 t) <-> 7<=m).
Proof.
  intro short. split;[intros [t yes];eapply lower;eauto|].
  intro fit. destruct (GroupSixUpper.upper short) as [t ok].
  replace m with (m-7+7) by lia.
  exists (GroupOptimum.idle _ t). intros w len. rewrite GroupOptimum.ignored. now apply ok.
Qed.

Theorem small p n m : p<=23 -> n<=5 ->
  ((exists t:strategy m, solves_at p n t) <-> n<=m).
Proof.
  intros pad few. split;[intros [t yes];exact (GroupBinary.linear yes)|].
  intro fit. assert (exactcost : exists t:strategy n, solves_at p n t).
  { destruct n as [|j].
    - exists (finish []). intros [|b w] len;[reflexivity|discriminate].
    - pose proof (@GroupUpper.upper p 0 j ltac:(lia) ltac:(lia)) as ok.
      replace ((j+2)*2^0-1) with (S j) in ok by (cbn [Nat.pow];lia).
      now replace (0+j+1) with (S j) in ok by lia. }
  destruct exactcost as [t ok]. replace m with (m-n+n) by lia.
  exists (GroupOptimum.idle _ t). intros w len. rewrite GroupOptimum.ignored. now apply ok.
Qed.

Print Assumptions lower.
Print Assumptions optimal.
Print Assumptions small.
