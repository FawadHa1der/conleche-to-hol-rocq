(** At the count returned by phase A, check_b runs the pending checker
    on [0,count) with header word 3. Its return preserves the exact heap
    from check_pending_go and replaces its return vector by [ACCEPT]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLAbiLayout
  AguaLAbiSequential AguaCheckerSourceProgram AguaCheckerSourcePart005
  AguaCheckerDriverAcceptance AguaLDriverPhases.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiSequential
  AguaLDriverPhases.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPhaseB.

Definition seed :=
  Ite (Compare AguaL.Eq (Glob 10) (Const (W 0)))
    (Seq (Assign 1 (Len64 242))
      (Seq (Copy64 (Plain 1) (Const (W 0)) (Plain 242) (Const (W 0)) (Var 1))
           (GSet 10 (Const (W 1))))) Skip.
Definition checks :=
  Seq (Ite (Compare Ult (Ld64 1 (Const (W 130))) (Glob 11)) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ult (Glob 11) (Glob 9)) (Stop (Const (W 0))) Skip)
  (Seq (Call [0%nat] "check_pending_go" [Glob 9; Glob 11; Ld64 241 (Const (W 3))])
       (Return [Const checkerAccept]))).

Lemma check_b_lookup :
  lookup AguaCheckerSourceProgram "check_b" = Some (FunDecl 0 2 (Seq seed checks)).
Proof.
  change (lookup AguaCheckerSourceProgram "check_b" = Some AguaCheckerSourceFn0178).
  reflexivity.
Qed.

Definition entry m count :=
  State (seqMem m 8 9 11 240 241 242 132 (W 0) count) (localsInit []).
Definition pendingState m count :=
  let s := entry m count in
  if X64Words.eqb (globals m 10) (W 0) then
    setHeap (setLoc s 1 (W 0)) (setGlobal (heap s) 10 (W 1))
  else s.

(** The source still executes the checked Copy64 when global 10 is zero.
    Array 242 is empty in this sequential layout, so both bounds hold. *)
Local Lemma zero_block (xs : list word) : blockBound (W 0) (W 0) xs = true.
Proof. unfold blockBound. apply Z.leb_le. change (0 <= Z.of_nat (List.length xs)). lia. Qed.

Lemma seed_step p k m count :
  step p k seed (entry m count) = Ok (Normal,pendingState m count).
Proof.
  assert (Flag : globals (heap (entry m count)) 10 = globals m 10) by reflexivity.
  assert (Empty : len64 (heap (entry m count)) (tier0 242) = W 0) by reflexivity.
  unfold seed, pendingState. cbn [step evalC evalE evalCmp bind].
  rewrite Flag. destruct (X64Words.eqb (globals m 10) (W 0)); [|reflexivity].
  cbn [step evalE evalWarr bind]. rewrite Empty.
  cbn [bind setLoc heap locals Nat.eqb]. rewrite !zero_block. reflexivity.
Qed.

Lemma current_count m count :
  ld64 (heap (pendingState m count)) (tier0 1) (W 130) = ld64 m (tier0 1) (W 130).
Proof. unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); reflexivity. Qed.

Lemma pending_high m count : globals (heap (pendingState m count)) 11 = count.
Proof. unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); reflexivity. Qed.

Lemma pending_low m count : globals (heap (pendingState m count)) 9 = W 0.
Proof. unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); reflexivity. Qed.

Lemma pending_header m count :
  ld64 (heap (pendingState m count)) (tier0 241) (W 3) = ld64 m (tier0 240) (W 3).
Proof.
  assert (Header : words (heap (pendingState m count)) (tier0 241) =
                   firstn 132 (words m (tier0 240))).
  { unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); reflexivity. }
  unfold ld64. rewrite Header, !getZ_word, nth_error_firstn. reflexivity.
Qed.

Local Lemma start_checks p k m count :
  step p k (Seq seed checks) (entry m count) = step p k checks (pendingState m count).
Proof.
  change ((r <- step p k seed (entry m count) ;;
           let '(sig,t) := r in
           match sig with Normal => step p k checks t | _ => Ok (sig,t) end)
          = step p k checks (pendingState m count)).
  rewrite seed_step. reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram abiFuelM U W ld64 pendingState.
Local Lemma not_below_zero w : (U w <? U (W 0)) = false.
Proof.
  apply Z.ltb_ge. rewrite U_W,Z.mod_small by (unfold wordModulus; lia).
  exact (proj1 (U_range w)).
Qed.

(** Equality of results includes failure when the header read or call fails. *)
Lemma phaseB_result k m count :
  ld64 m (tier0 1) (W 130) = Ok count ->
  run AguaCheckerSourceProgram (Datatypes.S k) "check_b" []
    (seqMem m 8 9 11 240 241 242 132 (W 0) count) =
  (tag <- ld64 m (tier0 240) (W 3) ;;
   called <- invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
     "check_pending_go" [W 0;count;tag] (pendingState m count) ;;
   Ok ([checkerAccept],heap (snd called))).
Proof.
  intro Read. unfold run. unfold invoke at 1. rewrite check_b_lookup.
  cbn [body heap]. rewrite exec_unroll. fold (entry m count). rewrite start_checks.
  cbn [checks step evalC evalCmp evalE evalArgs bind].
  rewrite current_count, Read. cbn [bind evalCmp].
  rewrite pending_high, Z.ltb_irrefl.
  cbn [bind step evalC evalCmp evalE evalArgs]. rewrite ?pending_high, pending_low, not_below_zero.
  cbn [bind step evalArgs evalE]. rewrite ?pending_low, ?pending_high, pending_header.
  destruct (ld64 m (tier0 240) (W 3)) as [tag|err]; [|reflexivity].
  cbn [bind]. destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "check_pending_go" [W 0;count;tag] (pendingState m count)) as [[returned last]|err];
    reflexivity.
Qed.

Definition PendingRun m count final :=
  exists k tag returned last, abiFuelM = Datatypes.S k /\
    ld64 m (tier0 240) (W 3) = Ok tag /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_pending_go" [W 0;count;tag] (pendingState m count) = Ok (returned,last) /\
    final = heap last.

Theorem phaseB_iff m count values final :
  ld64 m (tier0 1) (W 130) = Ok count ->
  (phaseB count m = Ok (values,final) <-> values = [checkerAccept] /\ PendingRun m count final).
Proof.
  intro Read. unfold phaseB, PendingRun. split.
  - destruct abiFuelM as [|k] eqn:Fuel.
    + unfold run, invoke. rewrite check_b_lookup. discriminate.
    + rewrite phaseB_result by exact Read.
      destruct (ld64 m (tier0 240) (W 3)) as [tag|err] eqn:Tag; cbn [bind]; [|discriminate].
      destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "check_pending_go" [W 0;count;tag] (pendingState m count)) as [[returned last]|err] eqn:Call;
        cbn [bind snd]; [|discriminate].
      intro Run. injection Run as Values Heap. subst values final.
      split; [reflexivity|]. exists k,tag,returned,last. repeat split; assumption.
  - intros [-> (k & tag & returned & last & Fuel & Tag & Call & ->)].
    rewrite Fuel, phaseB_result by exact Read. rewrite Tag. cbn [bind]. rewrite Call. reflexivity.
Qed.

End AguaLPendingPhaseB.
Print Assumptions AguaLPendingPhaseB.phaseB_result.
Print Assumptions AguaLPendingPhaseB.phaseB_iff.
