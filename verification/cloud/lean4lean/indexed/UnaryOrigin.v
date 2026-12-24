(** Optimal adaptive height can depend on the actual origin value.
    There is no promised bound on depth. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenSolve.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import UnaryTest UnaryLower UnarySpectrum UnaryBlind HiddenCap.

Definition decides U n (t:machine n) :=
  forall v, vlevel_wf U v -> run t v = recognize U v.
Definition respects U (H:nat -> nat) n (t:machine n) :=
  forall v, vlevel_wf U v -> forall xs, In xs (transcript t v) ->
    forall i, nth i xs 0 <= H (val [] v).

Definition demand U c :=
  match U with
  | 0 => 0
  | 1 => match c with 0 => 1 | _ => 2 end
  | _ => S (S c)
  end.

Lemma any_depth U n (t:machine n) d : decides U t -> solves_at U d t.
Proof. intros ok v wf _. exact (ok v wf). Qed.

Theorem many U H n (t:machine n) :
  2 <= U -> decides U t -> respects U H t ->
  U+3 <= n /\ forall c, S (S c) <= H c.
Proof.
  intros two good low. split.
  - exact (@HiddenSolve.necessary U 2 n t two (any_depth (d:=2) good)).
  - intro c. destruct (@exposed U c n t 0 1 (any_depth (d:=c) good) ltac:(lia) ltac:(lia) ltac:(lia))
      as (xs & m & pos & gt).
    destruct (@positive U c 1 ltac:(lia)) as [wf _].
    pose proof (low _ wf xs m 0) as le. rewrite shift_eval in le. cbn [nth Nat.add] in le. lia.
Qed.

Fixpoint add k v := match k with 0 => v | S n => VLSucc (add n v) end.

Lemma add_spec k v : vlevel_wf 1 v ->
  vlevel_wf 1 (add k v) /\ forall xs, val xs (add k v) = val xs v + k.
Proof.
  intro w. induction k as [|k [wf e]];cbn [add vlevel_wf vlevel_eval].
  - split;[assumption|intro;lia].
  - split;[exact wf|intro xs;rewrite e;lia].
Qed.

Lemma add_test k v : vlevel_wf 1 v ->
  recognize 1 (add k v) = recognize 1 v.
Proof.
  intro w. destruct (add_spec k w) as [wf e].
  rewrite (UnaryTest.exact wf),(UnaryTest.exact w),!e.
  apply eq_true_iff_eq. unfold test.
  rewrite !orb_true_iff,!andb_true_iff,!Nat.leb_le,!Nat.eqb_eq,!Nat.ltb_lt. lia.
Qed.

Lemma force deep k H n (t:machine n) :
  decides 1 t -> respects 1 H t ->
  cap deep <= H (val [] (bad deep) + k).
Proof.
  intros good low.
  destruct (rejects deep) as [wf [_ no]].
  destruct (accepts deep (cap deep)) as [wf' [_ yes]].
  destruct (add_spec k wf) as [a e]. destruct (add_spec k wf') as [b f].
  assert (diff : run t (add k (other deep (cap deep))) <> run t (add k (bad deep))).
  { rewrite (good _ b),(good _ a),(add_test k wf),(add_test k wf'),yes,no. discriminate. }
  destruct (separate diff) as [xs [m ne]].
  rewrite f,e in ne. pose proof (low _ a xs m 0) as le. rewrite e in le.
  pose proof (@region deep (cap deep) xs (le_n _) ltac:(lia)). lia.
Qed.

Theorem single H n (t:machine n) :
  decides 1 t -> respects 1 H t ->
  3 <= n /\ forall c, demand 1 c <= H c.
Proof.
  intros good low. split.
  - refine (@count (bad true) (other true) 3 _ n t (fun i _ => @differs true 2 _ t (le_n _) (any_depth (d:=2) good) i)).
    intros i j xs il jl di dj.
    exact (eq_trans (eq_sym (@region true i xs ltac:(cbn;lia) di)) (@region true j xs ltac:(cbn;lia) dj)).
  - intros [|c].
    + exact (@force false 0 H n t good low).
    + exact (@force true c H n t good low).
Qed.

Definition probe (c:nat) := match c with 0 => [] | _ => [2] end.
Definition unary : machine 3 :=
  query [] (fun c => query [1] (fun a => query (probe c) (fun b =>
    stop (if c =? 0 then a <=? 1 else test c a b)))).

Theorem adaptive : decides 1 unary /\ respects 1 (demand 1) unary.
Proof.
  split.
  - intros v wf. unfold unary. cbn [run]. rewrite (UnaryTest.exact wf).
    destruct (Nat.eqb_spec (val [] v) 0);[|destruct (val [] v);[lia|reflexivity]].
    rewrite e. unfold test. apply eq_true_iff_eq.
    rewrite orb_true_iff,andb_true_iff,!Nat.leb_le,Nat.eqb_eq,Nat.ltb_lt.
    destruct (live v 0) eqn:l.
    + pose proof (@dominates v 0 l [2]) as le. cbn [nth] in le. lia.
    + pose proof (@stationary v 0 l 1) as eq. change (val [1] v = val [] v) in eq. lia.
  - intros v wf xs mem i. cbn [unary transcript] in mem.
    destruct mem as [<-|[<-|[<-|[]]]];destruct (val [] v),i as [|[|i]];cbn;lia.
Qed.

Print Assumptions any_depth.
Print Assumptions many.
Print Assumptions add_spec.
Print Assumptions add_test.
Print Assumptions force.
Print Assumptions single.
Print Assumptions adaptive.
