(** One assignment supplies all three level values. The selector and
    the constructor determine the appropriate test set before scanning. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import SharedLevel PrefixMatchBridge PrefixMatchStream
  LimitDecl LimitGate TwinTyped TwinSpectrumGrid TwinSpectrum TwinDecision
  RayLabels RayMinimum TwinRayZero.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition target (i b:bool) v j w :=
  vlevel_equiv v j /\ vlevel_equiv v w /\ (i = b \/ vlevel_equiv v VLZero).

Definition row v j w xs := (vlevel_eval xs v, vlevel_eval xs j, vlevel_eval xs w).
Definition test (i b:bool) (values:nat*nat*nat) :=
  let '(x,y,z) := values in (x =? y) && (x =? z) && (Bool.eqb i b || (x =? 0)).
Definition passes i b tests v j w :=
  forallb (fun xs => test i b (row v j w xs)) tests.

Lemma passes_spec i b tests v j w :
  passes i b tests v j w = true <->
  forall xs, In xs tests ->
    vlevel_eval xs v = vlevel_eval xs j /\ vlevel_eval xs v = vlevel_eval xs w /\
    (i = b \/ vlevel_eval xs v = 0).
Proof.
  unfold passes,row,test. rewrite forallb_forall.
  split;intros h xs m;specialize (h xs m);rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Bool.eqb_true_iff in *;tauto.
Qed.

Lemma passes_always i b tests v j w :
  target i b v j w -> passes i b tests v j w = true.
Proof.
  intros [vj [vw cond]]. apply passes_spec. intros xs _.
  split;[apply vj|]. split;[apply vw|]. destruct cond;[auto|right;apply H].
Qed.

Definition bounded U d u := vlevel_wf U u /\ depth u <= d.
Definition sufficient U d i b tests :=
  forall v j w, bounded U d v -> bounded U d j -> bounded U d w ->
    passes i b tests v j w = true -> target i b v j w.

Theorem matched U d i tests : sufficient U d i i tests <-> complete U d tests.
Proof.
  split.
  - intros h v j hv hj dv dj e.
    refine (proj1 (h v j v (conj hv dv) (conj hj dj) (conj hv dv) _)).
    apply passes_spec. intros xs m. split;[apply e,m|auto].
  - intros h v j w [hv dv] [hj dj] [hw dw] pass.
    rewrite passes_spec in pass. split;[apply (h v j hv hj dv dj)|split;[apply (h v w hv hw dv dw)|auto]].
    + intros xs m. exact (proj1 (pass xs m)).
    + intros xs m. exact (proj1 (proj2 (pass xs m))).
Qed.

Theorem crossed U d i b tests : i <> b ->
  (sufficient U d i b tests <-> adequate U d tests).
Proof.
  intro ne. split.
  - intros h v hv dv e. pose proof (conj hv dv) as ok.
    assert (p : passes i b tests v v v = true).
    { apply passes_spec. intros xs m. split;[reflexivity|]. split;[reflexivity|right;apply e,m]. }
    destruct (h _ _ _ ok ok ok p) as [_ [_ [bad|good]]];[contradiction|assumption].
  - intros h v j w [hv dv] [hj dj] [hw dw] pass.
    rewrite passes_spec in pass.
    assert (zv : vlevel_equiv v VLZero).
    { apply h;[exact hv|exact dv|]. intros xs m. destruct (pass xs m) as [_ [_ [bad|zero]]];tauto. }
    assert (zj : vlevel_equiv j VLZero).
    { apply h;[exact hj|exact dj|]. intros xs m. rewrite <- (proj1 (pass xs m)). apply zv. }
    assert (zw : vlevel_equiv w VLZero).
    { apply h;[exact hw|exact dw|]. intros xs m. rewrite <- (proj1 (proj2 (pass xs m))). apply zv. }
    split;[intro xs;rewrite zv,zj;reflexivity|]. split;[intro xs;rewrite zv,zw;reflexivity|auto].
Qed.

Definition suite U d i b := if Bool.eqb i b then samples U d else probes U d.
Definition price U d i b := if Bool.eqb i b then minimum_size U d else cost U d.

Theorem optimum U d i b :
  sufficient U d i b (suite U d i b) /\ length (suite U d i b) = price U d i b /\
  forall tests, sufficient U d i b tests -> price U d i b <= length tests.
Proof.
  unfold suite,price. destruct (Bool.eqb_spec i b) as [->|ne].
  - setoid_rewrite matched. exact (RayMinimum.exact U d).
  - setoid_rewrite (crossed _ _ _ ne). exact (tight U d).
Qed.

Definition cap v j w := Nat.max (depth v) (Nat.max (depth j) (depth w)).
Definition check U v i j b w :=
  scoped U v && scoped U j && scoped U w &&
    passes i b (suite U (cap v j w) i b) v j w.

Theorem agreement U v i j b w : check U v i j b w = accepts U v i j b w.
Proof.
  apply Bool.eq_true_iff_eq. unfold check,accepts. rewrite !andb_true_iff,
    !scoped_exact,orb_true_iff,Bool.eqb_true_iff.
  split.
  - intros [[[hv hj] hw] p].
    apply (proj1 (optimum U (cap v j w) i b)) in p;try (unfold bounded,cap;split;[assumption|lia]).
    destruct p as [vj [vw test]].
    rewrite (same_exact hv hj),(same_exact hv hw),(@same_exact U v VLZero hv I). tauto.
  - intros [[[[[hv hj] hw] vj] vw] test]. split;[tauto|].
    apply passes_always. rewrite (@same_exact U v VLZero hv I) in test.
    exact (conj (proj1 (same_exact hv hj) vj) (conj (proj1 (same_exact hv hw) vw) test)).
Qed.

Theorem call ds tr E U G v M l r i j b w :
  chunks ds -> certified ds tr E -> find_decl nameF ds = Some small -> VCtxWF E U G ->
  (VExprWF E U G (spine v M l r (tag i j) (leaf b w)) <->
   inputs E U G v M l r /\ check U v i j b w = true).
Proof.
  intros formed state hit ctx. rewrite agreement. exact (@TwinDecision.exact ds tr E U G v M l r i j b w formed state hit ctx).
Qed.

Example calls :
   check 2 (VLParam 0) true (VLParam 0) false (VLParam 0) = false /\
   check 2 (VLParam 0) true (VLMax VLZero (VLParam 0)) true (VLParam 0) = true /\
   check 2 VLZero false (VLIMax (VLParam 0) VLZero) true VLZero = true /\
   check 2 VLZero false (VLIMax (VLParam 2) VLZero) true VLZero = false /\
   check 0 VLZero false VLZero true VLZero = true /\
   price 4 2 false true = 1 /\ price 4 2 true true = 48.
Proof. repeat split;reflexivity. Qed.

Print Assumptions passes_spec.
Print Assumptions passes_always.
Print Assumptions matched.
Print Assumptions crossed.
Print Assumptions optimum.
Print Assumptions agreement.
Print Assumptions call.
Print Assumptions calls.
