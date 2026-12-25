(** Resolve every admitted one-row site, including those that the
    static probe cannot classify at any depth. Reflection and the
    existence of a Scott classifier have different boundaries. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel PatternConfluence.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple DLeafMachine Scott Reduction.
From Bridge Require Observe.
From Live Require Twins.
From Peel Require Diagonal.
From Relay Require GraphResult.
From Least Require Domain DomainRun Compute Classify Spine Trap.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation closed:=(@Arrows.scoped unit 0).

Fixpoint width e :=
  match e with EApp f _=>S (width f) | _=>0 end.
Definition constant e := match e with ELam _ _ _ _=>true | _=>false end.

Lemma length v n : Trap.spine n (forget v) -> width (body v)=n.
Proof.
  induction v as [i|a t ih|f ih x _] in n|-*;cbn [forget label];intro h;inversion h;subst.
  - reflexivity.
  - change (S (width (body f))=S n0). f_equal. now apply ih.
Qed.

Section Admitted.
Variables (a u:tree) (t:tm tree) (q:nat) (colour:tm unit->tm tree).
Hypotheses (accepted:check_declarations q [] (Domain.inputs a u t)=Accept (Domain.rows a u t))
  (erase:forall p,forget (colour p)=p).
Local Abbreviation P := (Observe.succeeds (Domain.rows a u t) [Twins.z] colour).
Local Abbreviation output := (Compute.output [a] t).
Local Abbreviation site := (Observe.reflects (Domain.rows a u t) [Twins.z] colour).
Local Abbreviation answers := (Diagonal.answers (Domain.rows a u t) [Twins.z] colour).
Let ty:=proj2 (proj1 (Domain.admitted a u t q) accepted).

Lemma meaning p : closed p -> (P p <-> wh_halts (Arrows.sub 0 p (forget t))).
Proof.
  intro sc. assert (ok:Arrows.scoped 0 (colour p)).
  { apply (proj1 (scoped_label (fun _=>tt) _ _)). change (Arrows.scoped 0 (forget (colour p))).
    now rewrite erase. }
  unfold Observe.succeeds. rewrite (@DomainRun.halts a u t (colour p) (DLeafMachine.scope ty) ok).
  now rewrite erase.
Qed.

Theorem reduction :
  exists v,output=body v /\ Arrows.scoped 1 (forget v) /\
    (forall z,~wh_step (forget v) z) /\
    (forall p,closed p -> (P p <-> wh_halts (Arrows.sub 0 p (forget v)))).
Proof.
  pose proof (@Compute.exact [a] t u ty [] [] _ (Compute.need [a] t)
    (@GraphResult.bindings [a])) as run. rewrite Nat.leb_refl in run.
  destruct (proj1 (@result_image [] [] (ctx [a]) 1 bottom B t output
      (@GraphResult.bindings [a]) (DLeafMachine.scope ty) (readable [] _))
      (ex_intro _ _ run)) as (v&path&eq&norm).
  pose proof (@label_scope_steps 1 _ _ (DLeafMachine.scope ty) path) as scope.
  exists v. split;[exact eq|]. split;[exact (proj2 (scoped_label (fun _=>tt) v 1) scope)|].
  split;[assumption|]. intros p sc. rewrite meaning by exact sc. apply Spine.transport.
  rewrite forget_image. now exists v.
Qed.

Theorem reflection : site <-> output=EBVar 0.
Proof.
  destruct reduction as (v&same&sc&stop&law).
  assert (iff:site <-> forget v=var 0).
  { rewrite <-(@Spine.reflects (forget v) sc stop).
    split;intros h p ok;[rewrite <-law|rewrite law];auto. }
  rewrite iff,same. destruct v;cbn [body emit forget label];split;congruence.
Qed.

Theorem two_tests : site <-> ~P Reduction.omega /\ P Spine.delay.
Proof.
  destruct reduction as (v&same&sc&stop&law).
  rewrite (law Reduction.omega),(law Spine.delay) by (cbn;lia).
  change (site <-> Spine.passes (forget v)).
  rewrite (@Spine.two (forget v) sc stop), reflection,same.
  destruct v;cbn [body emit forget label];split;congruence.
Qed.

Theorem diagonal d : closed d -> (answers d <-> constant output=true).
Proof.
  intro hd. destruct reduction as (v&same&sc&stop&law). rewrite same.
  destruct (@Trap.cases (forget v) sc stop) as [[n head]|[b lambda]].
  - split.
    + intro claimed. exfalso. exact (@Trap.impossible P n (forget v) sc head law d hd claimed).
    + intro yes. destruct v;try discriminate. inversion head.
  - assert (always:forall p,closed p -> P p).
    { intros p ok. rewrite law,lambda by assumption. apply Spine.lambda. }
    split;[intro;destruct v;try discriminate;reflexivity|].
    intros _ r cr x y cx cy.
    assert (ok:closed (Scott.test d (Scott.code r) x y)) by
      exact (conj (conj (conj hd (Scott.code_closed r)) cx) cy).
    split;intros;split;intros;apply always;assumption.
Qed.

Theorem universal : constant output=false ->
  forall z,closed z -> (P (Trap.drop (width output) z) <-> wh_halts z).
Proof.
  intro no. destruct reduction as (v&same&sc&stop&law). rewrite same in no|-*.
  destruct (@Trap.cases (forget v) sc stop) as [[n head]|[b lambda]].
  - rewrite (@length v n head). exact (@Trap.embed P n (forget v) head law).
  - destruct v;discriminate.
Qed.

(** At the exact terminal depth an unknown has both negative
    consequences, but still admits universal computation by padding. *)
Theorem unknown :
  Classify.one a u t (Compute.depth [a] t)=None ->
  ~site /\ (forall d,closed d -> ~answers d) /\
    forall z,closed z -> (P (Trap.drop (width output) z) <-> wh_halts z).
Proof.
  rewrite Classify.read_one,(Classify.exact _ ty).
  unfold Classify.forecast. rewrite Nat.leb_refl. intro missing.
  assert (no:constant output=false) by (destruct output;try discriminate;reflexivity).
  split.
  - rewrite reflection. intro eq. rewrite eq in missing. discriminate.
  - split;[intros d cd;rewrite (diagonal _ cd),no;discriminate|now apply universal].
Qed.
End Admitted.

Print Assumptions length.
Print Assumptions meaning.
Print Assumptions reduction.
Print Assumptions reflection.
Print Assumptions two_tests.
Print Assumptions diagonal.
Print Assumptions universal.
Print Assumptions unknown.
