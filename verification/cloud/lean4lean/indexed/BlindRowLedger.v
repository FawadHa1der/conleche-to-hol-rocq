(** A two-stage oracle strategy. Store the initial measurement
    record once. Only an input oracle remains after this stage. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock.

Definition oracle := list nat -> nat.
Definition eval v : oracle := fun xs => val xs v.
Record reading := {
  input : oracle;
  start : nat;
  finish : nat;
  axes : list (nat * nat);
  first_board : nat;
  second_board : nat
}.

Definition collect U (f g:oracle) :=
  let a := f [] in let c := g [] in
  let ys := map (fun i => (i, g (ray i (high c)))) (seq 0 U) in
  let rs := map snd ys in
  Build_reading f a c ys (g (prepare c c c rs)) (g (prepare c c (S c) rs)).

Definition read (J:ranks) (K:width) (p:entry) :=
  collect (S (K (fst p))) (eval (J (fst p))) (eval (snd p)).
Definition accepted r :=
  (first_board r <=? finish r) && (second_board r <=? S (finish r)).

Lemma accepted_exact U u v :
  accepted (collect U (eval u) (eval v)) = run (blind U) v.
Proof.
  unfold accepted,collect,blind,eval.
  cbn [run first_board finish second_board]. rewrite inputs,map_map. reflexivity.
Qed.

Definition step b r := (start r <=? b) && (b <? finish r).
Fixpoint follow (rs:list reading) fuel b :=
  match fuel with
  | 0 => b
  | S j => match find (step b) rs with
           | Some r => follow rs j (finish r)
           | None => b end
  end.
Definition end_at rs := follow rs (length rs) 0.

Lemma pick J K b rs :
  find (step b) (map (read J K) rs) = option_map (read J K) (find (stepb J b) rs).
Proof.
  induction rs as [|p rs ih];[reflexivity|].
  cbn [find map]. change (step b (read J K p)) with (stepb J b p).
  destruct (stepb J b p);[reflexivity|assumption].
Qed.

Lemma end_exact J K rs : end_at (map (read J K) rs) = frontier J rs.
Proof.
  unfold end_at,frontier. rewrite length_map.
  assert (go : forall j b, follow (map (read J K) rs) j b = walk J rs j b).
  { induction j as [|j ih];intro b;[reflexivity|]. cbn [follow walk]. rewrite pick.
    destruct (find (stepb J b) rs) as [[n v]|];[apply ih|reflexivity]. }
  apply go.
Qed.

(** A batch contains exactly one fresh input query for each axis
    in the chosen group, including those that cannot win. *)
Definition batch b near (escape:bool) r :=
  if Bool.eqb (start r <=? b) near then
    map (fun p =>
      let h := if escape then S (start r)
               else digit (finish r) (finish r) (S b) (snd p) in
      let y := input r (ray (fst p) h) in
      (high (finish r) <=? snd p) && (y <=? if escape then start r else b))
    (axes r)
  else [].

Definition flag b near escape r := existsb (fun x => x) (batch b near escape r).
Definition sweep_at rs near escape := existsb (flag (end_at rs) near escape) rs.

Lemma map_exists A B (f:A -> B) (g:B -> bool) xs :
  existsb g (map f xs) = existsb (fun x => g (f x)) xs.
Proof. induction xs;[reflexivity|cbn;now rewrite IHxs]. Qed.

Lemma map_all A B (f:A -> B) (g:B -> bool) xs :
  forallb g (map f xs) = forallb (fun x => g (f x)) xs.
Proof. induction xs;[reflexivity|cbn;now rewrite IHxs]. Qed.

Lemma flag_exact b near escape U u v :
  flag b near escape (collect U (eval u) (eval v)) =
    if Bool.eqb (val [] u <=? b) near then scan escape U b u v else false.
Proof.
  unfold flag,batch,collect,eval. cbn [start axes].
  destruct (Bool.eqb _ _);[rewrite map_map,map_exists|];reflexivity.
Qed.

Lemma sweep_exact J K rs near escape :
  sweep_at (map (read J K) rs) near escape = sweep J K rs near escape.
Proof.
  unfold sweep_at,sweep. rewrite end_exact,map_exists.
  generalize (frontier J rs). intro b.
  induction rs as [|q l ih];[reflexivity|]. cbn [existsb].
  unfold read at 1. now rewrite flag_exact,ih.
Qed.

Definition decision (rs:list reading) (q:option nat) :=
  forallb accepted rs &&
    match q with
    | Some k => (k <=? end_at rs) || sweep_at rs true false
    | None => let far := sweep_at rs false true in sweep_at rs true (negb far)
    end.

Theorem exact J K rs W w : valid J K rs -> vlevel_wf W w ->
  ((regular K rs /\ equal_selectors (world J K rs) W w) <->
    decision (map (read J K) rs) (ceiling w) = true).
Proof.
  intros ok wf. rewrite (checked ok wf). unfold decision,answer,total_test.
  assert (cert : forallb accepted (map (read J K) rs) = certify K rs).
  { clear. rewrite map_all. unfold certify.
    induction rs as [|p rs ih];[reflexivity|]. cbn [forallb].
    unfold read at 1. now rewrite accepted_exact,ih. }
  rewrite cert,end_exact,!sweep_exact. reflexivity.
Qed.

Print Assumptions accepted_exact.
Print Assumptions pick.
Print Assumptions end_exact.
Print Assumptions map_exists.
Print Assumptions map_all.
Print Assumptions flag_exact.
Print Assumptions sweep_exact.
Print Assumptions exact.

(** Count complete batches, even when a Boolean could be decided
    partway through. The selector's own ceiling is given separately.
    Origins and the two output boards contribute four calls. *)
Definition opening r := 4 + length (axes r).
Definition cost (q:option nat) b far r :=
  opening r +
  match q with
  | Some _ => length (batch b true false r)
  | None => length (batch b false true r) + length (batch b true (negb far) r)
  end.

Lemma row_bill q b far U f g :
  cost q b far (collect U f g) =
    U + 4 + (match q with Some _ => if f [] <=? b then U else 0 | None => U end).
Proof.
  unfold cost,opening,batch,collect. cbn [axes start].
  destruct q, (f [] <=? b);cbn [Bool.eqb length];rewrite !length_map,length_seq;lia.
Qed.

Definition charge (q:option nat) (rs:list reading) :=
  let b := end_at rs in
  let far := match q with Some _ => false | None => sweep_at rs false true end in
  fold_right Nat.add 0 (map (cost q b far) rs).
Definition bound (K:width) (rs:list entry) :=
  fold_right Nat.add 0 (map (fun p => 2 * S (K (fst p)) + 4) rs).

Theorem budget J K rs q : charge q (map (read J K) rs) <= bound K rs.
Proof.
  unfold charge,bound. rewrite map_map.
  assert (go : forall b far, fold_right Nat.add 0 (map (fun p =>
    cost q b far (read J K p)) rs) <=
    fold_right Nat.add 0 (map (fun p => 2 * S (K (fst p)) + 4) rs)).
  { intros b far. induction rs as [|p rs ih];[reflexivity|].
    cbn [map fold_right]. unfold read at 1. rewrite row_bill.
    destruct q;[destruct (_ <=? b)|];lia. }
  apply go.
Qed.

Theorem all_charged J K rs : charge None (map (read J K) rs) = bound K rs.
Proof.
  unfold charge,bound. rewrite map_map.
  assert (go : forall b far, fold_right Nat.add 0 (map (fun p =>
    cost None b far (read J K p)) rs) =
    fold_right Nat.add 0 (map (fun p => 2 * S (K (fst p)) + 4) rs)).
  { intros b far. induction rs as [|p rs ih];[reflexivity|].
    cbn [map fold_right]. unfold read at 1. rewrite row_bill. lia. }
  apply go.
Qed.

Print Assumptions row_bill.
Print Assumptions budget.
Print Assumptions all_charged.
