(** [checker_level_equiv_zero_exact] assumes a closed scratch tier.
    A pending check runs inside scratch_enter. With either tier mode,
    isolate the exact forward-call exception that remains to be ruled
    out after the two actual structural comparisons and simplifications. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLLevelSimplify AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine
  Syntax LevelCompare X64Words AguaL AguaLStage
  AguaLArenaNameGraph AguaLArenaNameLevelInvariant AguaLRuntimeLevelMeaning
  AguaLRuntimeLevelGrowth AguaLLevelZeroMeaning AguaLLevelEquivCode
  AguaLRuntimeSelectedReturn AguaLEnvPromoteCv AguaLFrontLevelMeaning AguaLArenaPromotionList
  AguaLTemporaryLevelReset AguaCheckerSourceProgram AguaCheckerSourcePart030
  AguaCheckerSourcePart031 AguaCheckerLevelSimplify AguaCheckerLevelEqualZero.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph
  AguaLArenaNameLevelInvariant AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
  AguaLLevelZeroMeaning AguaLLevelEquivCode AguaLRuntimeSelectedReturn
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLFrontLevelMeaning AguaLTemporaryLevelReset.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingOpenLevel.

Lemma equiv_code : lookup AguaCheckerSourceProgram "lv_equiv" = Some exactLevelEquiv.
Proof.
  change (lookup AguaCheckerSourceProgram "lv_equiv" = Some AguaCheckerSourceFn0977).
  reflexivity.
Qed.
Lemma eq_code : lookup AguaCheckerSourceProgram "lvl_eq" = Some AguaCheckerSourceFn0998.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke run UniverseCompare.isEquiv.

Definition Fallback names levels m value :=
  Syntax.Level_simplify value <> Syntax.LZero /\
  exists fuel x zero s replies after,
    RuntimeLevelGrowth m (heap s) /\
    NameLevelInvariant names levels (heap s) /\
    RuntimeLevelRead levels (heap s) x (Syntax.Level_simplify value) /\
    RuntimeLevelRead levels (heap s) zero Syntax.LZero /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "lv_leq" [W 10000;x;zero;W 4294967296] s = Ok (replies,after) /\
    hd (W 0) replies = W 2.

Lemma forward fuel s signal final :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    levelEquivForward s = Ok (signal,final) ->
  hd (W 0) (retVal signal) = W 2 ->
  exists replies after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "lv_leq" [W 10000;locals s 2;locals s 3;W 4294967296] s = Ok (replies,after) /\
    hd (W 0) replies = W 2.
Proof.
  intros Body Answer.
  destruct (runtime_call_sequence _ _ [4] "lv_leq"
    [Const (W 10000);Var 2;Var 3;Const (W 4294967296)] _ s
    [W 10000;locals s 2;locals s 3;W 4294967296] signal final eq_refl Body)
    as (values & after & Call & Tail).
  exists values,after. split; [exact Call|].
  destruct (X64Words.eqb (hd (W 0) values) (W 2)) eqn:Two.
  - apply X64Words.eqb_spec. exact Two.
  - assert (Selected : evalC (Compare Ne (Var 4) (Const (W 2)))
       (setLocs after [4] values) = Ok true).
    { cbn [evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb]. rewrite Two. reflexivity. }
    destruct (runtime_immediate_return _ _ (Compare Ne (Var 4) (Const (W 2)))
      [Var 4] levelEquivReverse (setLocs after [4] values) [hd (W 0) values]
      signal final Selected eq_refl Tail) as [Result _].
    subst signal. exact Answer.
Qed.

Lemma nonzero value : value <> Syntax.LZero -> zeroReply value = W 0.
Proof. destruct value; intro Different; [contradiction|reflexivity|reflexivity|reflexivity|reflexivity]. Qed.

Lemma normalized fuel names levels m s value signal final :
  RuntimeLevelGrowth m (heap s) ->
  NameLevelInvariant names levels (heap s) ->
  RuntimeLevelRead levels (heap s) (locals s 2) (Syntax.Level_simplify value) ->
  RuntimeLevelRead levels (heap s) (locals s 3) Syntax.LZero ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    levelEquivNormalized s = Ok (signal,final) ->
  hd (W 0) (retVal signal) = W 2 ->
  UniverseCompare.isEquiv value Syntax.LZero = Some true \/ Fallback names levels m value.
Proof.
  intros Growth State Input Zero Body Answer.
  assert (Cases : Syntax.Level_simplify value = Syntax.LZero \/
                  Syntax.Level_simplify value <> Syntax.LZero).
  { destruct (Syntax.Level_simplify value); [left; reflexivity|right; discriminate|
      right; discriminate|right; discriminate|right; discriminate]. }
  destruct Cases as [Direct|Different].
  - left. exact (proj2 (UniverseCompare.isEquiv_zero_iff value) Direct).
  - right. split; [exact Different|].
    destruct (runtime_call_sequence _ _ [4] "lv_eq" [Var 2;Var 3] _ s
      [locals s 2;locals s 3] signal final eq_refl Body)
      as (values & after & Call & Tail).
    destruct (checker_level_equal_zero fuel levels s _ _ _ _ _
      (invariant_levels _ _ _ State) Input Zero Call) as [After Values].
    subst after values. rewrite (nonzero _ Different) in Tail.
    apply runtime_skip_branch in Tail; [|reflexivity].
    destruct (forward _ _ _ _ Tail Answer) as (replies & result & Run & Two).
    exists fuel,(locals s 2),(locals s 3),(setLocs s [4] [W 0]),replies,result.
    exact (conj Growth (conj State (conj Input (conj Zero (conj Run Two))))).
Qed.

(** Run the generated checker body using the open-mode contract.
    Only the lookup facts come from the generated binding. *)
Lemma checker_level_simplify_invariant fuel names levels s input value returned final :
  NameLevelInvariant names levels (heap s) ->
  RuntimeLevelRead levels (heap s) input value ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "lv_simp" [input] s = Ok (returned,final) ->
  locals final = locals s /\ RuntimeLevelGrowth (heap s) (heap final) /\
  NameLevelInvariant names levels (heap final) /\
  exists handle, returned = [handle] /\
    RuntimeLevelRead levels (heap final) handle (Syntax.Level_simplify value).
Proof.
  intros State Input Run.
  destruct (AguaLLevelSimplify.level_simplify_invariant AguaCheckerSourceProgram
    checker_level_node_lookup checker_temporary_level_allocate_lookup
    checker_level_combine_lookup checker_level_simplify_lookup
    fuel names levels s input value returned final State Input Run) as [Growth Result].
  split; [exact (@invoke_locals _ _ _ _ _ _ _ Run)|].
  split; [exact Growth|].
  exact (conj (runtime_growth_shared_invariant _ _ _ _ State Growth) Result).
Qed.

Lemma simplify fuel names levels s value signal final :
  NameLevelInvariant names levels (heap s) ->
  RuntimeLevelRead levels (heap s) (locals s 0) value ->
  RuntimeLevelRead levels (heap s) (locals s 1) Syntax.LZero ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    levelEquivLeftSimplify s = Ok (signal,final) ->
  hd (W 0) (retVal signal) = W 2 ->
  UniverseCompare.isEquiv value Syntax.LZero = Some true \/ Fallback names levels (heap s) value.
Proof.
  intros State Input Zero Body Answer.
  destruct (runtime_call_sequence _ _ [2] "lv_simp" [Var 0] _ s [locals s 0]
    signal final eq_refl Body) as (values & middle & Left & Tail).
  destruct (checker_level_simplify_invariant fuel names levels s _ _ _ _ State Input Left)
    as (Loc & First & Mid & x & Values & Read).
  subst values.
  pose proof (runtime_growth_read_invariant _ _ _ _ State First _ _ Zero) as StillZero.
  set (next := setLocs middle [2] [x]) in *.
  assert (NextZero : RuntimeLevelRead levels (heap next) (locals next 1) Syntax.LZero).
  { change (RuntimeLevelRead levels (heap middle) (locals middle 1) Syntax.LZero).
    rewrite Loc. exact StillZero. }
  destruct (runtime_call_sequence _ _ [3] "lv_simp" [Var 1] _ next [locals next 1]
    signal final eq_refl Tail) as (replies & after & Right & EndTail).
  destruct (checker_level_simplify_invariant fuel names levels next _ _ _ _ Mid NextZero Right)
    as (Loc' & Second & After & z & Replies & ReadZero).
  subst replies.
  pose proof (runtime_growth_read_invariant _ _ _ _ Mid Second _ _ Read) as StillRead.
  apply (normalized fuel names levels (heap s) (setLocs after [3] [z])
    value signal final (runtime_growth_trans _ _ _ First Second) After).
  - change (RuntimeLevelRead levels (heap after) (locals after 2) (Syntax.Level_simplify value)).
    rewrite Loc'. exact StillRead.
  - exact ReadZero.
  - exact EndTail.
  - exact Answer.
Qed.

Lemma equivalence fuel names levels m input zero value values next :
  NameLevelInvariant names levels m ->
  RuntimeLevelRead levels m input value -> RuntimeLevelRead levels m zero Syntax.LZero ->
  run AguaCheckerSourceProgram fuel "lv_equiv" [input;zero] m = Ok (values,next) ->
  hd (W 0) values = W 2 ->
  UniverseCompare.isEquiv value Syntax.LZero = Some true \/ Fallback names levels m value.
Proof.
  intros State Input Zero Call Answer.
  assert (Cases : value = Syntax.LZero \/ value <> Syntax.LZero).
  { destruct value; [left; reflexivity|right; discriminate|right; discriminate|
      right; discriminate|right; discriminate]. }
  destruct Cases as [Direct|Different].
  - left. subst value. apply UniverseCompare.isEquiv_refl.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ equiv_code (from_run _ _ _ _ _ _ Call))
      as (sig & last & Body & Values & _).
    destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
    change (body exactLevelEquiv) with levelEquivBody in Body.
    change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      levelEquivBody (AguaL.State m (localsInit [input;zero])) = Ok (sig,last)) in Body.
    set (s := AguaL.State m (localsInit [input;zero])) in *.
    destruct (runtime_call_sequence _ _ [4] "lv_eq" [Var 0;Var 1] _ s [input;zero]
      sig last eq_refl Body) as (replies & after & Eq & Tail).
    destruct (checker_level_equal_zero k levels s input zero value replies after
      (invariant_levels _ _ _ State) Input Zero Eq) as [After Replies].
    subst after replies. rewrite (nonzero _ Different) in Tail.
    apply runtime_skip_branch in Tail; [|reflexivity].
    rewrite Values in Answer.
    exact (simplify k names levels (setLocs s [4] [W 0]) value sig last State Input Zero Tail Answer).
Qed.

Theorem reset_compare fuel names levels m input zero value values next :
  NameLevelInvariant names levels m ->
  FrontLevelMeaning levels m input value -> FrontLevelMeaning levels m zero Syntax.LZero ->
  run AguaCheckerSourceProgram fuel "lvl_eq" [input;zero] m = Ok (values,next) ->
  hd (W 0) values = W 2 ->
  UniverseCompare.isEquiv value Syntax.LZero = Some true \/
    Fallback names levels (temporaryLevelReset m) value.
Proof.
  intros State Input Zero Call Answer.
  destruct (@invoke_body _ _ _ _ _ _ _ _ eq_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & _).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0998] in Body.
  destruct (temporary_level_reset_step _ _ _ _ _ _ Body) as [_ Tail].
  clear Body. rename Tail into Body.
  cbn [step evalArgs evalE bind setHeap heap locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
  lazymatch type of Body with
  | context [run AguaCheckerSourceProgram k "lv_equiv" ?args ?mem] =>
      destruct (run AguaCheckerSourceProgram k "lv_equiv" args mem)
        as [[answers after]|err] eqn:Equiv
  end; cbn [step evalArgs evalE bind setLocs setLoc locals localsInit nth hd tl Nat.eqb] in Body;
    [|discriminate Body].
  injection Body as Result EndHeap. subst sig.
  rewrite Values in Answer.
  exact (equivalence k names levels (temporaryLevelReset m) input zero value answers after
    (temporary_level_reset_shared_invariant _ _ _ State) (temporary_level_reset_front_invariant _ _ _ _ _ State Input)
    (temporary_level_reset_front_invariant _ _ _ _ _ State Zero) Equiv Answer).
Qed.

End AguaLPendingOpenLevel.
Print Assumptions
  AguaLPendingOpenLevel.forward
  AguaLPendingOpenLevel.equivalence
  AguaLPendingOpenLevel.reset_compare.
