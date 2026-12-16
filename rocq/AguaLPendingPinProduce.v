(** Reach the actual level-list, string and literal interners with
    their caller-provided offset and length below the current frontier.
    No allocation precondition is added to the ambient graph invariant. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLPendingPinAllocate AguaLArenaSlots
  AguaLArenaWriteRecordValue AguaLArenaWriteRecord AguaLArenaPoolAddress
  AguaLFrontPoolRoom AguaLFrontIdGet
  AguaCheckerSourceProgram AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLPendingPinAllocate AguaLArenaSlots
  AguaLArenaWriteRecordValue AguaLArenaWriteRecord AguaLArenaPoolAddress
  AguaLFrontPoolRoom AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinProduce.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.

Lemma skip_plain k a b s : plain a = true -> (forall t, Scope k b t) -> Scope k (Seq a b) s.
Proof.
  intros A B. split; [exact (usual _ _ _ A)|intros t _; exact (B t)].
Qed.
Local Ltac skip_prefix := apply skip_plain; [reflexivity|intro].
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.
Local Ltac finish_call :=
  split; [|intros mid _; apply usual; reflexivity];
  intros values Args; reduce_body Args;
  injection Args as Replies; subst values; split; [reflexivity|].

Lemma equality (a b : Z) : a = b -> a <= b.
Proof. lia. Qed.
Lemma high_storage m v :
  Storage (set64 m (tier0 1) (W 131) v) -> Storage m.
Proof. unfold Storage,PoolSmall. rewrite !size_set64. trivial. Qed.
Lemma high_top m v :
  poolTop (set64 m (tier0 1) (W 131) v) = poolTop m.
Proof.
  unfold poolTop. apply read_word_set64_index. intro E. apply (f_equal U) in E.
  change (131 = 0) in E. discriminate.
Qed.

Lemma rom_levels k m xs :
  Scope k (body AguaCheckerSourceFn1452) (State m (localsInit xs)).
Proof.
  cbn [AguaCheckerSourceFn1452 body].
  skip_prefix. skip_prefix. skip_prefix. apply skip_plain; [reflexivity|intro priorState].
  split; [apply usual; reflexivity|]. intros stored Run.
  reduce_body Run.
  destruct (bind_ok Run) as [[vs afterAlloc] [Call Done]]. injection Done as Final. subst stored.
  destruct (stack _ _ _ _ _ _ Call) as (Vals & Restore & Live). subst vs.
  split; [apply usual; reflexivity|]. intros fresh RestoreCount.
  reduce_body RestoreCount. rewrite Restore in RestoreCount.
  match type of RestoreCount with
  | context [bound ?i ?arr] => destruct (bound i arr); [|discriminate]
  end.
  injection RestoreCount as Final. subst fresh.
  finish_call. try rewrite Restore. intros StorageAfter.
  change (U (poolTop (heap priorState)) + U (locals priorState 1%nat) <=
    U (poolTop (set64 (heap afterAlloc) (tier0 1) (W 131) (locals priorState 2%nat)))).
  cbn [heap setHeap setLoc] in StorageAfter.
  rewrite high_top.
  apply equality. exact (Live (high_storage _ _ StorageAfter)).
Qed.

Lemma rom_name k m xs :
  Scope k (body AguaCheckerSourceFn1456) (State m (localsInit xs)).
Proof.
  cbn [AguaCheckerSourceFn1456 body].
  skip_prefix. skip_prefix. skip_prefix. apply skip_plain; [reflexivity|intro priorState].
  split; [|intros mid _; apply usual; reflexivity].
  split; [|exact I]. split; [apply usual; reflexivity|].
  intros stored Run. reduce_body Run.
  destruct (bind_ok Run) as [[vs afterAlloc] [Call Done]]. injection Done as Final. subst stored.
  destruct (put _ _ _ _ _ _ Call) as (Vals & Restore & Live). subst vs.
  finish_call. try rewrite Restore. intros Size.
  change (U (poolTop (heap priorState)) + U (locals priorState 4%nat) <= U (poolTop (heap afterAlloc))).
  apply equality. exact (Live Size).
Qed.

Local Transparent bound.
Lemma literal_bound m value :
  bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  let mid := poolStore m (poolTop m) value in
  bound (W 0) (words mid (tier0 1)) = true ->
  let final := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1)) in
  Storage final -> U (poolTop m) + U (W 1) <= U (poolTop final).
Proof.
  intros Inside mid Ctl final Size. apply equality.
  refine (copied m mid (W 1) _ _ Size); [|unfold mid,poolStore; intro a; apply size_set64].
  unfold bound in Inside. apply Z.ltb_lt in Inside.
  unfold PoolRoom. rewrite one_unsigned. lia.
Qed.
Local Opaque bound.
Lemma rom_lit k m xs :
  Scope k (body AguaCheckerSourceFn1454) (State m (localsInit xs)).
Proof.
  cbn [AguaCheckerSourceFn1454 body].
  split; [exact I|]. intros p Read. reduce_body Read.
  destruct (ld64 m (tier0 1) (W 0)) as [offset|err] eqn:Value; reduce_body Read; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Value) as Same.
  change (poolTop m = offset) in Same. subst offset.
  injection Read as Final. subst p.
  split; [exact I|]. intros q Tier. reduce_body Tier. injection Tier as Final. subst q.
  split; [exact I|]. intros r Index. reduce_body Index. injection Index as Final. subst r.
  split; [apply usual; reflexivity|]. intros u Guard.
  cbn [step] in Guard. destruct (bind_ok Guard) as [stop [_ Continue]].
  destruct stop; [destruct (bind_ok Continue) as [v [_ Bad]]; discriminate|].
  injection Continue as Final. subst u.
  split.
  - split; [|exact I]. finish_call.
    intros _. change (U (poolTop m) + U (W 0) <= U (poolTop m)). rewrite zero_unsigned. lia.
  - intros v Empty. cbn [step] in Empty.
    destruct (bind_ok Empty) as [empty [_ Branch]]. destruct empty.
    + destruct (bind_ok Branch) as [[fl branchState] [Enter Exit]].
      destruct fl; [|discriminate|discriminate].
      destruct (bind_ok Exit) as [values [_ Bad]]. discriminate.
    + injection Branch as Final. subst v.
      split; [exact I|]. intros w Store. reduce_body Store.
      match type of Store with
      | context [bound ?i ?arr] => destruct (bound i arr) eqn:Inside; [|discriminate]
      end.
      injection Store as Final. subst w.
      split; [exact I|]. intros z Advance. reduce_body Advance.
      match type of Advance with
      | context [bound ?i ?arr] => destruct (bound i arr) eqn:Control; [|discriminate]
      end.
      injection Advance as Final. subst z.
      finish_call. exact (literal_bound m (localsInit xs 0%nat) Inside Control).
Qed.

End AguaLPendingPinProduce.
Print Assumptions AguaLPendingPinProduce.rom_levels
  AguaLPendingPinProduce.rom_name
  AguaLPendingPinProduce.literal_bound
  AguaLPendingPinProduce.rom_lit.
