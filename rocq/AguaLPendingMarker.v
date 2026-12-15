(** A successful phase A run other than the frontend rejection returns
    exactly one word. Its low 63 bits are the pending count in the final
    heap. This rules out a direct ACCEPT from check_a. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLBceState
  AguaLAbiInitialHeap AguaLPendingCell AguaLPendingPush AguaLPendingProgram
  AguaCheckerSourceProgram AguaCheckerSourcePart039 AguaCheckerTable
  AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls AguaCheckerEntryAfterFrontend
  AguaCheckerInstallFoldTrace AguaLInstallFoldTrace AguaLInstallFoldOrdered.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads AguaLBceState
  AguaLAbiInitialHeap AguaLPendingCell AguaLPendingProgram.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMarker.

Lemma source_writes : programSafe AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma source_push : PushLookup AguaCheckerSourceProgram.
Proof.
  assert (Same : AguaCheckerSourceFn1263 = AguaLPendingPush.pushFunction)
    by (vm_compute; reflexivity).
  unfold PushLookup. rewrite <- Same. vm_compute; reflexivity.
Qed.

Lemma initial_set_global t input pins mode value :
  PendingBound (setGlobal (initialHeap t input pins) mode value).
Proof. exact (initial t input pins). Qed.

Local Opaque AguaCheckerSourceProgram checkerTable exec invoke run U W add ld64.
Definition marker n := add (W halfModulus) n.
Definition pending m n :=
  ld64 m (tier0 1) (W 130) = Ok n /\ U n <= pendingLimit.

Lemma marker_spec n : U n <= pendingLimit ->
  U (marker n) = halfModulus + U n /\ sub (marker n) (W halfModulus) = n.
Proof.
  intro Small. apply marker_room in Small. pose proof (U_range n) as Range.
  assert (Half : U (W halfModulus) = halfModulus).
  { rewrite U_W, Z.mod_small; unfold halfModulus, wordModulus; lia. }
  assert (Value : U (marker n) = halfModulus + U n).
  { unfold marker. rewrite add_unsigned, Half, Z.mod_small;
      unfold halfModulus, wordModulus in *; lia. }
  split; [exact Value|]. unfold sub. rewrite Value, Half.
  replace (halfModulus + U n - halfModulus) with (U n) by lia. apply W_U.
Qed.

(** No extra length premise is needed. The limit read by install_fold_go
    is itself a word and hence has a representable natural index. *)
Definition Installation k s final :=
  exists pins pinned limit acc folded packed compacted,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] s = Ok (pins,pinned) /\
    ld64 (heap pinned) (tier0 67) (W 0) = Ok limit /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;limit;W 0] (setLoc (setLocs pinned [2%nat] pins) 3 limit)
      = Ok ([acc],folded) /\
    AguaLInstallFoldOrdered.Ordered AguaCheckerSourceProgram "install_decl_step"
      0 (Z.to_nat (U limit)) (W 0) (heap pinned) acc (heap folded) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc])
      = Ok (packed,compacted) /\
    final = setLocs compacted [2%nat] packed.

Lemma ordered k limit start values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "install_fold_go" [W 0;limit;W 0] start = Ok (values,final) ->
  exists acc, values = [acc] /\
    AguaLInstallFoldOrdered.Ordered AguaCheckerSourceProgram "install_decl_step"
      0 (Z.to_nat (U limit)) (W 0) (heap start) acc (heap final).
Proof.
  intro Call. destruct (checker_install_fold_trace _ _ _ _ _ _ _ Call)
    as (acc & Values & _ & Trace).
  exists acc. split; [exact Values|].
  pose proof (U_range limit) as Range.
  apply AguaLInstallFoldOrdered.complete.
  - rewrite Z2Nat.id by lia. exact (proj2 Range).
  - rewrite Z2Nat.id by lia. rewrite W_U. exact Trace.
Qed.

Lemma tail k s sig final :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    checkerAfterPreparation s = Ok (sig,final) ->
  Installation k s final /\
  exists n, ld64 (heap final) (tier0 1) (W 130) = Ok n /\ sig = Returned [marker n].
Proof.
  intro Run. unfold checkerAfterPreparation in Run.
  cbn [step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "intern_all_pins" [] s) as [[pins pinned]|err] eqn:Pins;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  rewrite setLocs_heap in Run.
  destruct (ld64 (heap pinned) (tier0 67) (W 0)) as [limit|err] eqn:Limit;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  set (start := setLoc (setLocs pinned [2%nat] pins) 3 limit) in *.
  assert (Third : locals start 3 = limit) by reflexivity.
  rewrite Third in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "install_fold_go" [W 0;limit;W 0] start) as [[vs folded]|err] eqn:Fold;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  destruct (ordered _ _ _ _ _ Fold) as (acc & Values & Trace). subst vs.
  assert (Fourth : locals (setLocs folded [4%nat] [acc]) 4 = acc) by reflexivity.
  assert (Zero : locals (setLocs folded [4%nat] [acc]) 0 = locals folded 0) by reflexivity.
  rewrite Fourth, Zero in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc]))
    as [[packed compacted]|err] eqn:Pack;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  destruct (ld64 (heap (setLocs compacted [2%nat] packed)) (tier0 1) (W 130))
    as [n|err] eqn:Read; cbn [bind] in Run; [|discriminate].
  injection Run as Signal Final. subst sig final. split.
  - exists pins,pinned,limit,acc,folded,packed,compacted.
    exact (conj Pins (conj Limit (conj Fold (conj Trace (conj Pack eq_refl))))).
  - exists n. exact (conj Read eq_refl).
Qed.

Local Opaque checkerAfterPreparation.
Definition Installed fuel final :=
  exists k s sig last, fuel = Datatypes.S k /\ final = heap last /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation s = Ok (sig,last) /\ Installation k s last.

Theorem phase_a input pins mode value fuel args values final :
  run AguaCheckerSourceProgram fuel "check_a" args
    (setGlobal (initialHeap checkerTable input pins) mode value) = Ok (values,final) ->
  values = [W 1] \/
    (Installed fuel final /\ exists n, pending final n /\ values = [marker n]).
Proof.
  intro Run.
  pose proof (run_bound _ fuel "check_a" args (setGlobal (initialHeap checkerTable input pins) mode value)
    values final source_writes source_push eq_refl Run
    (initial_set_global checkerTable input pins mode value)) as Bound.
  destruct (checker_arena_entry _ _ _ _ _ _ _ _ Run)
    as (_ & _ & k & sig & last & next & Fuel & Values & Final & _ & _ & _ & Arena).
  destruct (checker_entry_frontend_calls _ _ _ _ Arena)
    as (pinValues & pinned & preludeValues & prelude & frontValues & front & _ & _ & _ & Front).
  rewrite checker_after_frontend_definition in Front.
  cbn [step evalC evalCmp evalE bind] in Front.
  destruct (eqb (locals (setLocs front [1%nat] frontValues) 1) (W 0)) eqn:Zero;
    cbn [negb step evalArgs evalE bind] in Front.
  - right.
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "prepare_prelude" [] (setLocs front [1%nat] frontValues)) as [[vs ready]|err] eqn:Prepare;
      cbn [bind] in Front; [|discriminate].
    destruct (tail _ _ _ _ Front) as [Calls (n & Read & Signal)].
    split.
    + exists k,(setLocs ready [2%nat] vs),sig,last.
      exact (conj Fuel (conj Final (conj Front Calls))).
    + exists n. rewrite Final in Bound |- *. split; [exact (conj Read (Bound n Read))|].
      rewrite Values, Signal. reflexivity.
  - injection Front as Signal EndState. left. rewrite Values. subst sig. reflexivity.
Qed.

End AguaLPendingMarker.
Print Assumptions AguaLPendingMarker.source_writes.
Print Assumptions AguaLPendingMarker.phase_a.
