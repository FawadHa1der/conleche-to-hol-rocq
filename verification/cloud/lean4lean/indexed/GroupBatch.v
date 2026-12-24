(** Exact cost without adaptivity. Remove a most refined test.
    In a separated set at most one secret can be in its chosen
    class, since every coarser test is constant there too. *)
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

Definition agrees_on p qs w v :=
  forall q, In q qs -> response p q w = response p q v.
Definition separates p qs (ws:list (list bool)) :=
  forall w v, In w ws -> In v ws -> agrees_on p qs w v -> w = v.

Lemma peak qs : qs<>[] -> exists q, In q qs /\ forall c, In c qs -> rank c<=rank q.
Proof.
  induction qs as [|q qs ih];[contradiction|].
  intros _. destruct qs as [|a qs].
  - exists q. cbn. split;[auto|]. intros c [<-|[]]. lia.
  - destruct (ih ltac:(discriminate)) as [c [mem top]].
    destruct (le_dec (rank q) (rank c)).
    + exists c. split;[now right|]. intros b [<-|m];auto.
    + exists q. split;[now left|]. intros b [<-|m];[lia|]. specialize (top _ m). lia.
Qed.

Lemma peel p n qs ws q : 24<=p -> NoDup ws ->
  (forall w, In w ws -> length w=n) ->
  (forall c, In c qs -> rank c <= rank q) -> separates p qs ws ->
  exists rest, NoDup rest /\ incl rest ws /\ length ws <= S (length rest) /\
    forall v, In v rest -> chosen n q <> label (rank q) v.
Proof.
  intros pad nd size top detect.
  destruct (in_dec (list_eq_dec Bool.bool_dec) (chosen n q) (map (label (rank q)) ws)) as [hit|miss].
  - apply in_map_iff in hit as [w [pick mem]].
    destruct (in_split _ _ mem) as [l [r ->]].
    exists (l++r). destruct (NoDup_remove _ _ _ nd) as [uniq absent].
    assert (sub : incl (l++r) (l++w::r)).
    { intros v h. apply in_app_iff in h. apply in_app_iff. cbn. tauto. }
    split;[assumption|]. split;[assumption|]. split.
    + rewrite !length_app. cbn. lia.
    + intros v inrest other. apply absent.
      assert (eq : w=v).
      { apply detect;[exact mem|now apply sub|].
        intros c m. apply same_answer;[assumption|rewrite (size w mem),(size v (sub _ inrest));auto|].
        left. apply (@GroupUniform.refine (rank c) (rank q));[apply top,m|congruence]. }
      now rewrite eq.
  - exists ws. split;[assumption|]. split;[apply incl_refl|]. split;[lia|].
    intros v mem eq. apply miss. rewrite eq. now apply in_map.
Qed.

Theorem cells p n qs ws : 24<=p -> NoDup ws ->
  (forall w, In w ws -> length w=n) -> separates p qs ws ->
  length ws <= S (length qs).
Proof.
  intro pad. remember (length qs) as m eqn:cost. revert qs ws cost.
  induction m as [|m ih];intros qs ws cost nd size detect.
  - destruct qs as [|q qs];[|discriminate].
    destruct ws as [|x [|y ws]];try (cbn;lia).
    assert (x=y) by (apply detect;[now left|now right;left|intros q bad;contradiction]).
    subst y. inversion nd as [|? ? bad _]. apply False_rect,bad. now left.
  - destruct (@peak qs ltac:(intros ->;discriminate)) as [q [mem top]].
    destruct (@peel p n qs ws q pad nd size top detect) as [rest [uniq [sub [many gone]]]].
    destruct (in_split _ _ mem) as [l [r ->]].
    assert (short : m=length (l++r)) by (rewrite length_app in *;cbn in cost;lia).
    assert (few : length rest<=S m).
    { apply (ih (l++r));[exact short|exact uniq|intros;apply size,sub;assumption|].
      intros w v iw iv ok. apply detect;[now apply sub|now apply sub|].
      intros c testc. apply in_app_iff in testc.
      destruct testc as [inl|[<-|inr]].
      - apply ok,in_app_iff;auto.
      - pose proof (size _ (sub _ iw)) as a. pose proof (size _ (sub _ iv)) as b.
        apply same_answer;[assumption|congruence|right]. rewrite a,b. auto.
      - apply ok,in_app_iff;auto. }
    lia.
Qed.

Print Assumptions peak.
Print Assumptions peel.
Print Assumptions cells.

Definition trial p n w := ask_for opaque (hide p w) true (12+n+p).

Lemma membership p n w v : length w=n ->
  ((exists out, response p (trial p n v) w = Accept out) <-> w=v).
Proof. intros <-. apply reveals,le_n. Qed.

Theorem fixed_upper p n :
  exists qs, length qs=2^n-1 /\ separates p qs (words n).
Proof.
  pose proof (ShapeHistoryWords.count n) as cnt.
  pose proof (ShapeHistoryWords.coverage n) as widths.
  destruct (words n) as [|x ws].
  - cbn in cnt. exfalso. exact (Nat.pow_nonzero 2 n ltac:(lia) (eq_sym cnt)).
  - exists (map (trial p n) ws). split;[rewrite length_map;cbn [length] in cnt;lia|].
    intros w v iw iv eq.
    pose proof (proj1 (widths _) iw) as a. pose proof (proj1 (widths _) iv) as b.
    assert (row : forall z, In z ws -> (w=z <-> v=z)).
    { intros z hit. rewrite <-(@membership p n w z a),<-(@membership p n v z b).
      setoid_rewrite (eq (trial p n z) (in_map _ _ _ hit)). reflexivity. }
    destruct iw as [<-|mw],iv as [same|mv];try congruence.
    + apply (proj2 (row v mv));reflexivity.
    + symmetry. apply (proj1 (row w mw));reflexivity.
    + apply (proj2 (row v mv));reflexivity.
Qed.

Theorem fixed_lower p n qs : 24 <= p -> separates p qs (words n) ->
  2^n <= S (length qs).
Proof.
  intros pad detect. rewrite <-ShapeHistoryWords.count.
  apply (@cells p n qs _ pad);[|intros w h;now apply ShapeHistoryWords.coverage|exact detect].
  pose proof (@ShapeHistoryWords.separate _ n (@id (list bool)) (fun _ _ h => h)) as H.
  now rewrite map_id in H.
Qed.

Theorem fixed p n m : 24 <= p ->
  ((exists qs, length qs <= m /\ separates p qs (words n)) <-> 2^n-1<=m).
Proof.
  intro pad. split.
  - intros [qs [small good]]. pose proof (@fixed_lower p n qs pad good). lia.
  - intro fit. destruct (fixed_upper p n) as [qs [size good]]. exists qs. split;[lia|exact good].
Qed.

Print Assumptions membership.
Print Assumptions fixed_upper.
Print Assumptions fixed_lower.
Print Assumptions fixed.
