(** The level-comparison call graph writes only high controls and
    memo / temporary arrays. Along the successful guard path the
    decoded group and its parameter meanings therefore survive the
    cache probe, any recomputation, and the copy into work space. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import AguaLPendingInvariantFrames
  Syntax X64Words AguaL
  AguaLArenaHandle AguaLArenaMemory AguaLArenaNameStores AguaLArenaNameLevelInvariant
  AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontNameMeaning
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv AguaLAllocationFrame
  AguaLHoistFrame AguaLHoistEffects AguaLHoistNamesFrame AguaLHoistFullReadbackFrame
  AguaLPinVectorMeaning AguaLPendingDecode AguaLPendingSyntax AguaLPendingLevelMemo
  AguaLPendingValueCalls AguaLPendingGuardCalls AguaLPendingGuardSlice AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL
  AguaLArenaHandle AguaLArenaMemory AguaLArenaNameStores AguaLArenaNameLevelInvariant
  AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontNameMeaning
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv AguaLAllocationFrame
  AguaLHoistFrame AguaLHoistEffects AguaLPinVectorMeaning AguaLPendingDecode
  AguaLPendingSyntax AguaLPendingLevelMemo AguaLPendingValueCalls AguaLPendingGuardCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardFrame.

Definition safe name := existsb (String.eqb name)
  ["lh_mk";"lq_find";"lq_put";"lv_cases";"lv_cases_at";"lv_comb";"lv_dist1";
   "lv_dist2";"lv_eq";"lv_equiv";"lv_imax";"lv_imax_l";"lv_imax_r";"lv_leq";
   "lv_node";"lv_rest";"lv_simp";"lv_subsimp";"lv_subst";"lvl_eq";"lvl_eq_c";
   "lvl_eq_rec";"pin_word"].

Lemma safe_checked : hoistProgramSafeb safe AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram run W U add encode.

Lemma preserved k name args m answers t :
  safe name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (answers,t) ->
  HoistFrame m t.
Proof.
  intros Safe Call.
  exact (proj2 (hoist_invoke_frame safe AguaCheckerSourceProgram name k args _ _ _
    (hoist_program_closed _ _ safe_checked) Safe (from_run _ _ _ _ _ _ Call))).
Qed.

Lemma transfer graph before after values ns :
  HoistFrame before after -> NameStores graph before ->
  Forall2 (FrontNameMeaning before) values ns ->
  Forall2 (FrontNameMeaning after) values ns.
Proof.
  intros Frame Names ListRead. induction ListRead as [|w n values ns Head Tail IH].
  - constructor.
  - constructor; [exact (AguaLHoistNamesFrame.name _ _ _ _ _ Frame Names Head)|exact IH].
Qed.

Lemma readback names levels lists graph before after group hdr body :
  HoistFrame before after -> NameStores names before ->
  UniverseListsObserved lists before -> ExprObserved graph before ->
  raw_read levels before group hdr body -> raw_read levels after group hdr body.
Proof.
  intros Frame Names Lists Graph (Name & Params & Ty & Value).
  split; [exact (AguaLHoistNamesFrame.name _ _ _ _ _ Frame Names Name)|].
  split; [exact (transfer _ _ _ _ _ Frame Names Params)|].
  split; [exact (AguaLHoistFullReadbackFrame.expression _ _ _ _ _ _ Frame Names Lists Graph _ _ Ty)|
          exact (AguaLHoistFullReadbackFrame.expression _ _ _ _ _ _ Frame Names Lists Graph _ _ Value)].
Qed.

Definition Copied k v g group level m next :=
  exists n compared off len loaded bounded checked validated,
    k = Datatypes.S (Datatypes.S n) /\
    AguaLPendingLevelMemo.Trace k level (pinned m) m compared /\
    HoistFrame m compared /\
    Slice n (add g (W 1)) compared off len loaded /\
    AguaLPendingGuardSlice.Vector compared off len (cvLevels (cv group)) loaded /\
    Loose n (value_word group) loaded bounded /\
    Free n (value_word group) bounded checked /\
    Params n off len (value_word group) checked validated /\
    Constants n v (value_word group) validated next.

Theorem copy k v g group level m next :
  decVG (erecP m) (Z.to_nat (U g)) = Some group ->
  Guards k v g (value_word group) level m next ->
  Copied k v g group level m next.
Proof.
  intros Decode (pins & ready & reply & compared & checked & Pin & Equal & Two & Install).
  destruct (AguaLPendingLevelMemo.pin _ _ _ _ Pin) as [Same [Values _]]. subst ready pins.
  pose proof (preserved k "lvl_eq_c" _ _ _ _ eq_refl Equal) as Frame.
  assert (Live : decVG (active compared) (Z.to_nat (U g)) = Some group).
  { change (decVG (erecP compared) (Z.to_nat (U g)) = Some group).
    rewrite (pool_run k "lvl_eq_c" _ _ _ _ eq_refl Equal). exact Decode. }
  destruct (AguaLPendingGuardCalls.install _ _ _ _ _ _ _ Install)
    as (_ & n & Fuel & off & len & loaded & bounded & tested & validated & Slice & Calls).
  exists n,compared,off,len,loaded,bounded,tested,validated.
  split; [exact Fuel|].
  split; [exact (AguaLPendingLevelMemo.answer _ _ _ _ _ _ Equal Two)|].
  split; [exact Frame|]. split; [exact Slice|].
  split; [exact (AguaLPendingGuardSlice.vector _ _ _ _ _ _ _ Live Slice)|exact Calls].
Qed.

Theorem parameters names levels lists graph k v g group level m next hdr body :
  decVG (erecP m) (Z.to_nat (U g)) = Some group ->
  NameLevelInvariant names levels m -> UniverseListsObserved lists m -> ExprObserved graph m ->
  raw_read levels m group hdr body ->
  Guards k v g (value_word group) level m next ->
  exists n compared off len loaded bounded checked validated,
    k = Datatypes.S (Datatypes.S n) /\
    AguaLPendingLevelMemo.Trace k level (pinned m) m compared /\
    HoistFrame m compared /\ AllocationFrame compared loaded /\
    U len = Z.of_nat (List.length (cv_lparams hdr)) /\
    NamedVector loaded off (cv_lparams hdr) /\
    NameLevelInvariant names levels loaded /\ raw_read levels loaded group hdr body /\
    Loose n (value_word group) loaded bounded /\
    Free n (value_word group) bounded checked /\
    Params n off len (value_word group) checked validated /\
    Constants n v (value_word group) validated next.
Proof.
  intros Decode State Lists Graph Read Calls.
  destruct (copy _ _ _ _ _ _ _ Decode Calls)
    as (n & compared & off & len & loaded & bounded & checked & validated &
        Fuel & Branch & Frame & _ & Vector & Rest).
  destruct (AguaLPendingGuardSlice.frame _ _ _ _ _ Vector) as [Allocation _].
  pose proof (AguaLHoistFrame.trans _ _ _ Frame (allocation_hoist _ _ Allocation)) as Both.
  pose proof (invariant_names _ _ _ State) as Stores.
  pose proof (proj1 (proj2 Read)) as Meaning.
  pose proof (transfer _ _ _ _ _ Frame Stores Meaning) as BeforeCopy.
  exists n,compared,off,len,loaded,bounded,checked,validated.
  split; [exact Fuel|]. split; [exact Branch|]. split; [exact Frame|]. split; [exact Allocation|].
  split.
  - rewrite (proj1 (proj2 Vector)).
    pose proof (@Forall2_length _ _ _ _ _ Meaning) as Length. rewrite map_length in Length.
    rewrite Length. reflexivity.
  - split.
    + exact (AguaLPendingGuardSlice.names _ _ _ _ _ _ _
        (AguaLHoistNamesFrame.stores _ _ _ Frame Stores) BeforeCopy Vector).
    + split; [exact (AguaLPendingInvariantFrames.hoist _ _ _ _ Both State)|].
      split; [exact (readback _ _ _ _ _ _ _ _ _ Both Stores Lists Graph Read)|exact Rest].
Qed.

End AguaLPendingGuardFrame.
Print Assumptions
  AguaLPendingGuardFrame.copy
  AguaLPendingGuardFrame.parameters.
