(** At an actual promote_new_consts invocation the number passed to both
    walkers is the unsigned minimum of the requested count and CTL[128].
    Keep the dependency on the promoted cells explicit, including the exact
    reached list call and its result. No postcondition for indexing assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLEnvPromoteFrame AguaLEnvPromoteFlow AguaLEnvPromoteNew
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingRuleHeaders AguaLPendingRuleErase AguaLPendingRuleIndex
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingRuleStored
  AguaLPendingTempListScratchIwParam AguaLPendingRuleRomCi AguaLPendingBasisWidth
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleIndexConsts.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation Banks := AguaLPendingNameFrame.banks.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.

Lemma code : lookup P "promote_new_consts" = Some AguaCheckerSourceFn1350.
Proof. reflexivity. Qed.

Definition inside f := existsb (String.eqb f)
  ["promote_ci_list";"promote_ci";"erec_rd1";"erec_rd2";"erec_rd3";"erec_rd4";"erec_rd5";
   "erec_wr1";"erec_wr2";"erec_wr3";"erec_wr4";"erec_wr5";"erec_alloc";"erec_cp";
   "pci_plain";"pci_defn";"pci_ctor";"pci_ind";"pci_rec";"pci_mk";"cv_wr";"promote_cv";
   "promote_caps";"caps_parts";"caps_wr";"pn_at";"pe_at";"ps_at";"rec_block";"rule_wr";
   "promote_fire";"promote_rules";"promote_rule";"promote_slice";
   "promote_n_list";"promote_l_list";"promote_e_list"] || AguaLEnvPromoteFrame.allowed f.
Definition policy (p : program) := forallb (fun e => negb (inside (fst e)) ||
  forallb (fun a => arraySafeb a inside (body (snd e))) Banks) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall a, In a Banks -> ArrayClosed a inside p.
Proof.
  induction p as [|[f code0] rest IH];intros All a A name fd Good At0;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At0. destruct (String.eqb name f) eqn:E.
  - injection At0 as Eq. subst fd. apply String.eqb_eq in E. subst name.
    rewrite Good in Head. cbn [negb orb] in Head.
    rewrite forallb_forall in Head. exact (Head a A).
  - exact (IH Tail a A name fd Good At0).
Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64
  exec invoke run abiFuelM.

Local Transparent ld64.
Lemma prior k args s vs t :
  invoke P (exec P k) "promote_ci_list" args s = Ok (vs,t) ->
  forall p, Row (heap t) p -> Row (heap s) p.
Proof.
  intros Call p (a & h & stamp & A & Read & LiveStamp & Ptr).
  pose proof (call_array_preserved a inside P k "promote_ci_list" args s vs t
    (closed P checked a A) eq_refl Call (tier0 a) eq_refl) as Same.
  unfold ld64 in Read,Ptr. rewrite Same in Read,Ptr.
  exists a,h,stamp. exact (conj A (conj Read (conj LiveStamp Ptr))).
Qed.
Local Opaque ld64.

Definition count top n := if U top <? U n then top else n.
Lemma count_min top n : U (count top n) = Z.min (U top) (U n).
Proof.
  unfold count. destruct (U top <? U n) eqn:Smaller.
  - apply Z.ltb_lt in Smaller. lia.
  - apply Z.ltb_ge in Smaller. lia.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Ready := (AguaLPendingRuleIndex.Ready input pins).
Local Notation small := AguaLPendingRuleHistoryAllocation.reached.
Local Notation take := (AguaLPendingRuleRomCi.call input pins).

Lemma list_preserves k args s vs t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "promote_ci_list" args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Small Call.
  pose proof (AguaLEnvPromoteFlow.walks _ _ _ AguaLEnvPromoteNew.driver_check
    AguaLEnvPromoteNew.record_handles (pool (heap s)) k "promote_ci_list" args s vs t
    eq_refl (AguaLPendingRuleRecursor.initial _ Small) Call) as Kept.
  exact (AguaLPendingRuleBanks.transport input pins (heap s) (heap t)
    Kept (prior _ _ _ _ _ Call)).
Qed.

(** This obligation refers to cells in the list writer's result, before
    the first index write. It does not demand a successful later index. *)
Definition Promoted := forall k es s d n stamp vs t,
  At "promote_new_consts" (Datatypes.S k) (Call [4%nat] "promote_ci_list" es) s ->
  stamp = locals s 1 ->
  evalArgs es s = Ok [W 4000000000;d;n] ->
  U n <= U d + 1 ->
  run P k "promote_ci_list" [W 4000000000;d;n] (heap s) = Ok (vs,t) ->
  Ready t stamp d n.

Definition calls :=
  Seq (Call [4%nat] "erase_installed" [Binary BSub (Var 2) (Const (W 1));Var 3])
  (Seq (Call [4%nat] "promote_ci_list" [Const (W 4000000000);Binary BSub (Var 2) (Const (W 1));Var 3])
  (Seq (Call [4%nat] "index_promoted" [Var 1;Binary BSub (Var 2) (Const (W 1));Var 3])
    (Return [Const (W 0)]))).

Local Ltac simplify H :=
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl heap] in H.

Lemma perform k s r t :
  Promoted ->
  At "promote_new_consts" (Datatypes.S k) calls s ->
  U (locals s 3) <= U (locals s 2) ->
  step P (exec P k) calls s = Ok (r,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Build Site Room Run Valid Known. unfold calls in Site,Run.
  destruct (take _ _ _ _ _ _ _ _ _ Site Run)
    as (args & reply & u & Read & Erased & Next & Body).
  simplify Read. injection Read as Eq. subst args.
  destruct (AguaLPendingRuleErase.installed input pins k _ (heap s) reply u
    (small _ _ _ _ _ _ Site) Erased Valid Known) as [Live1 Pub1].
  destruct (take _ _ _ _ _ _ _ _ _ Next Body)
    as (args & values & v & Args & Written & Later & Tail).
  pose proof Args as Original. simplify Args. injection Args as Eq. subst args.
  assert (Enough : U (locals s 3) <= U (sub (locals s 2) (W 1)) + 1).
  { destruct (X64Words.eqb (locals s 2) (W 0)) eqn:Zero.
    - apply X64Words.eqb_spec in Zero. rewrite Zero in Room.
      assert (Z0 : U (W 0) = 0) by (rewrite U_W;reflexivity).
      pose proof (U_range (sub (locals s 2) (W 1))). lia.
    - rewrite (AguaLPendingBasisWidth.pred _ Zero). lia. }
  pose proof (Build k _ _ (sub (locals s 2) (W 1)) (locals s 3) (locals s 1) values v
    (@First _ _ _ _ _ _ _ _ _ Next) eq_refl Original Enough Written) as Good.
  cbn [heap setLocs setLoc] in Written.
  destruct (list_preserves k _ (State u (localsInit [])) values (State v (localsInit []))
    (small _ _ _ _ _ _ Next) (from_run _ _ _ _ _ _ Written) Live1 Pub1) as [Live2 Pub2].
  destruct (take _ _ _ _ _ _ _ _ _ Later Tail)
    as (args & indexed & w & Actual & Third & _ & End0).
  simplify Actual. injection Actual as Eq. subst args.
  cbn [step evalArgs evalE bind] in End0. injection End0 as Signal Done. subst t.
  exact (AguaLPendingRuleIndex.preserve input pins k (locals s 1) (sub (locals s 2) (W 1))
    (locals s 3) v indexed w (small _ _ _ _ _ _ Later) Third Good Live2 Pub2).
Qed.


Definition guard := Ite (Compare AguaL.Eq (Var 0) (Const (W 0))) (Return [Const (W 0)]) Skip.
Definition select := Ite (Compare AguaL.Ult (Var 2) (Var 0)) (Assign 3 (Var 2)) Skip.
Definition whole := Seq guard (Seq (Assign 2 (Ld64 1 (Const (W 128))))
  (Seq (Assign 3 (Var 0)) (Seq select calls))).
Lemma actual : body AguaCheckerSourceFn1350 = whole.
Proof. reflexivity. Qed.

Lemma next k a b s mid r t :
  step P (exec P k) (Seq a b) s = Ok (r,t) ->
  step P (exec P k) a s = Ok (Normal,mid) ->
  step P (exec P k) b mid = Ok (r,t).
Proof. cbn [step]. intros Run Head. rewrite Head in Run. exact Run. Qed.

Lemma finish k a b s mid r t vals :
  step P (exec P k) (Seq a b) s = Ok (r,t) ->
  step P (exec P k) a s = Ok (Returned vals,mid) ->
  t = mid.
Proof.
  cbn [step]. intros Run Head. rewrite Head in Run. cbn [bind] in Run.
  injection Run as Flag Done. subst t. reflexivity.
Qed.

Lemma readable k x a i rest s r t :
  step P (exec P k) (Seq (Assign x (Ld64 a (Const i))) rest) s = Ok (r,t) ->
  exists v, ld64 (heap s) (tier0 a) i = Ok v.
Proof.
  cbn [step evalE bind]. destruct (ld64 (heap s) (tier0 a) i) as [v|err].
  - intros _. exists v. reflexivity.
  - discriminate.
Qed.

Lemma clamp k s r t :
  Promoted ->
  At "promote_new_consts" (Datatypes.S k) (Seq select calls) s ->
  locals s 3 = locals s 0 ->
  step P (exec P k) (Seq select calls) s = Ok (r,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Build Site Before Body Valid Known.
  set (mid := if U (locals s 2) <? U (locals s 0)
              then setLoc s 3 (locals s 2) else s).
  assert (Choice : step P (exec P k) select s = Ok (Normal,mid)).
  { unfold select,mid. cbn [step evalC evalCmp evalE bind].
    destruct (U (locals s 2) <? U (locals s 0));reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Site Choice) as More.
  pose proof (next _ _ _ _ _ _ _ Body Choice) as Remaining.
  assert (Kept : heap mid = heap s).
  { unfold mid. destruct (U (locals s 2) <? U (locals s 0));reflexivity. }
  assert (Height : locals mid 3 = count (locals s 2) (locals s 0) /\ locals mid 2 = locals s 2).
  { unfold mid,count. destruct (U (locals s 2) <? U (locals s 0));split;first [reflexivity|exact Before]. }
  assert (Bound : U (locals mid 3) <= U (locals mid 2)).
  { destruct Height as [A B]. rewrite A,B,count_min. lia. }
  refine (perform k mid r t Build More Bound Remaining _ _);rewrite Kept;assumption.
Qed.

Theorem consts fuel n stamp m vs t :
  Promoted ->
  At "promote_new_consts" fuel (body AguaCheckerSourceFn1350) (State m (localsInit [n;stamp])) ->
  run P fuel "promote_new_consts" [n;stamp] m = Ok (vs,t) ->
  Live m -> Published m -> Live t /\ Published t.
Proof.
  intros Build Site Run Valid Known.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  cbn [heap] in Body. rewrite actual in Site,Body. unfold whole in Site,Body.
  set (s := State m (localsInit [n;stamp])) in Site,Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero.
  - assert (Done : step P (exec P k) guard s = Ok (Returned [W 0],s)).
    { unfold guard,s. cbn [step evalC evalCmp evalE evalArgs bind locals localsInit nth].
      rewrite Zero. reflexivity. }
    pose proof (finish _ _ _ _ _ _ _ _ Body Done) as Exit.
    subst last. exact (conj Valid Known).
  - assert (Continue : step P (exec P k) guard s = Ok (Normal,s)).
    { unfold guard,s. cbn [step evalC evalCmp evalE bind locals localsInit nth].
      rewrite Zero. reflexivity. }
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Site Continue) as Path.
    pose proof (next _ _ _ _ _ _ _ Body Continue) as Rest.
    destruct (readable _ _ _ _ _ _ _ _ Rest) as [top Read].
    destruct (AguaLPendingRuleRomCi.assign input pins "promote_new_consts" k _ _ _ _ _ _ top Path Rest Read)
      as [Next Work].
    destruct (AguaLPendingRuleRomCi.assign input pins "promote_new_consts" k _ _ _ _ _ _ n
      Next Work eq_refl) as [There Tail].
    exact (clamp k _ _ _ Build There eq_refl Tail Valid Known).
Qed.

Theorem reached owner k outputs es s n stamp vs t :
  Promoted ->
  At owner (Datatypes.S k) (Call outputs "promote_new_consts" es) s ->
  evalArgs es s = Ok [n;stamp] ->
  invoke P (exec P k) "promote_new_consts" [n;stamp] s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Build Site Args Run.
  exact (consts k n stamp (heap s) vs (heap t) Build
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Site Args code) (as_run _ _ _ _ _ _ Run)).
Qed.
End Loaded.
End AguaLPendingRuleIndexConsts.
Print Assumptions ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.code
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.checked
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.closed
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.prior
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.count_min
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.list_preserves
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.perform
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.actual
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.next
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.finish
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.readable
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.clamp
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.consts
  ConLeche.AguaLPendingRuleIndexConsts.AguaLPendingRuleIndexConsts.reached.
