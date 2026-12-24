(** Realize every scoped semantic instance in the actual public
    comparison problem. The lower bound prices numerical queries to
    one operand. It does not price evaluation of the source code. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes UniverseSoundness SemanticModel.
From Joint Require Import UniverseCompleteness HiddenModel.
From Joint Require SupportJoint SupportSurvey.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require LevelNormalize LevelReflect WinnerExact.
From Joint Require LevelThreshold.

From Joint Require LevelSort.

Fixpoint write (ps:list name) (v:VLevel) :=
  match v with
  | VLZero => LZero
  | VLSucc x => LSucc (write ps x)
  | VLMax x y => LMax (write ps x) (write ps y)
  | VLIMax x y => LIMax (write ps x) (write ps y)
  | VLParam i => LParam (nth i ps NameAnon)
  end.

Lemma slot ps i : NoDup ps -> i < length ps ->
  index_of_name ps (nth i ps NameAnon) = Some i.
Proof.
  intro nd. revert i. induction nd as [|x rest fresh nd ih];intros [|i] lt;
    cbn [index_of_name length nth] in *;try lia.
  - now rewrite name_eqb_refl.
  - destruct (name_eqb (nth i rest NameAnon) x) eqn:e.
    + exfalso. apply fresh. rewrite <- (name_eqb_eq _ _ e). apply nth_In. lia.
    + now rewrite ih by lia.
Qed.

Lemma roundtrip ps v : NoDup ps -> vlevel_wf (length ps) v ->
  vlevel_of_level ps (write ps v) = Some v /\ check_level ps (write ps v) = Accept tt.
Proof.
  intros nd wf.
  assert (read : vlevel_of_level ps (write ps v) = Some v).
  { induction v;cbn [vlevel_wf] in wf;cbn [write vlevel_of_level].
    - reflexivity.
    - now rewrite IHv.
    - now rewrite IHv1,IHv2 by tauto.
    - now rewrite IHv1,IHv2 by tauto.
    - now rewrite (slot nd wf). }
  split;[exact read|].
  unfold check_level. rewrite (@LevelThreshold.clean _ _ _ read).
  assert (ok : level_wf ps (write ps v) = true).
  { clear read. induction v;cbn [vlevel_wf] in wf;cbn [write level_wf].
    - reflexivity.
    - auto.
    - apply andb_true_iff. tauto.
    - apply andb_true_iff. tauto.
    - apply name_mem_spec,nth_In,wf. }
  now rewrite ok.
Qed.

Section Public.
Variable ps : list name.
Hypothesis nd : NoDup ps.
Let d := length ps.

Definition cost a b := LevelSort.checked_fuel (write ps a) (write ps b).
Definition accepts a b :=
  check_defeq (cost a b) [] ps empty_context (ESort (write ps a)) (ESort (write ps b)) = Accept tt.

Theorem meaning a b : vlevel_wf d a -> vlevel_wf d b ->
  (accepts a b <-> forall xs, vlevel_eval xs a = vlevel_eval xs b).
Proof.
  intros wa wb. destruct (@roundtrip ps a nd wa) as [ra ca],(@roundtrip ps b nd wb) as [rb cb].
  unfold accepts,cost. rewrite (@LevelSort.checked ps _ _ _ _ ra rb [] empty_context _ ca cb),
    Nat.leb_refl,<- (SupportJoint.decision wa wb). unfold d.
  destruct (run _ _);split;intro h;try reflexivity;discriminate.
Qed.

Theorem optimal n :
  (forall a, vlevel_wf d a -> exists t:machine n,
    forall b, vlevel_wf d b -> (run t b = true <-> accepts a b)) <->
  WinnerExact.budget d <= n.
Proof.
  rewrite <- WinnerExact.optimum. split;intros all a wa;
    destruct (all a wa) as [t decide];exists t;intros b wb.
  - rewrite (decide b wb). exact (meaning wa wb).
  - rewrite (meaning wa wb). exact (decide b wb).
Qed.
End Public.

Print Assumptions slot.
Print Assumptions roundtrip.
Print Assumptions meaning.
Print Assumptions optimal.
