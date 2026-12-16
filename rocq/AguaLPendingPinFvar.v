(** The two-word fvar insertion is different from packed pairs. Its
    read-only metadata prelude leaves all inputs alone. Its two actual field
    writes, both slot writes and the counter implement appendRecord. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLPendingPinWrites
  AguaLArenaWriteRecord AguaLCapacityWords AguaLBceArithmetic
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLPendingPinWrites
  AguaLArenaWriteRecord AguaLCapacityWords AguaLBceArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinFvar.
Local Notation P := AguaCheckerSourceProgram.

Fixpoint metadata st := match st with
  | Skip => true
  | Assign x _ => Nat.leb 4 x
  | Seq l r | Ite _ l r => metadata l && metadata r
  | _ => false
  end.
Lemma metadata_frame p k c s r t : metadata c = true -> step p k c s = Ok (r,t) ->
  r = Normal /\ heap t = heap s /\ forall j, (j < 4)%nat -> locals t j = locals s j.
Proof.
  revert s r t. induction c as
    [|x e|a i e|a i e|l IHl h IHh|b l IHl h IHh|b c IH|
     |es|xs f args|e|g e|a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros s r t Safe Run; cbn [metadata] in Safe; try discriminate.
  - cbn [step] in Run. injection Run as Signal Final. subst r t. split; [reflexivity|split; [reflexivity|intros; reflexivity]].
  - cbn [step] in Run. destruct (bind_ok Run) as [val [Read Done]].
    injection Done as Signal Final. subst r t.
    split; [reflexivity|split; [reflexivity|]]. intros j Bound.
    apply Nat.leb_le in Safe. cbn [setLoc locals].
    rewrite (proj2 (Nat.eqb_neq j x) ltac:(lia)). reflexivity.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[fl mid] [First Rest]].
    destruct (IHl _ _ _ A First) as [Signal [Heap Locals]]. subst fl.
    destruct (IHh _ _ _ B Rest) as [Done [Heap' Locals']].
    split; [exact Done|split; [exact (eq_trans Heap' Heap)|]].
    intros j Small. rewrite Locals',Locals by exact Small. reflexivity.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [decision [Guard Rest]]. destruct decision.
    + exact (IHl _ _ _ A Rest).
    + exact (IHh _ _ _ B Rest).
Qed.

Definition prelude := match body (code CFVar) with Seq leftSide _ => leftSide | _ => Skip end.
Lemma checked : metadata prelude = true.
Proof. vm_compute. reflexivity. Qed.
Definition writeFvar rest :=
  (Seq (Assign 4 (Ld64 1 (Binary BAdd (Const (W 26)) (Var 0))))
  (Seq (Ite (Compare AguaL.Ule (Const (W 67108864)) (Var 4)) (Stop (Const (W 0))) Skip)
  (Seq (Ite (COr (Compare AguaL.Ule (Binary BShr (Len64T 25 (Var 0)) (Const (W 1))) (Var 4)) (Compare AguaL.Ule (Len64T 61 (Var 0)) (Var 4))) (Stop (Const (W 560))) Skip)
  (Seq (Assign 5 (Binary BMul (Var 4) (Const (W 2))))
  (Seq (Assign 11 (Ld64T 26 (Var 0) (Const (W 0))))
  (Seq (St64T 25 (Var 0) (Var 5) (Var 1))
  (Seq (St64T 25 (Var 0) (Binary BAdd (Var 5) (Const (W 1))) (Var 2))
  (Seq (Assign 12 (Binary BOr (Var 1) (Binary BShl (Var 2) (Const (W 32)))))
  (Seq
  (Seq (Assign 13 (Binary BAdd (Ld64T 26 (Var 0) (Const (W 1))) (Const (W 2))))
  (Seq (St64T 26 (Var 0) (Binary BAdd (Var 13) (Binary BMul (Var 3) (Const (W 2)))) (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 4)) (Const (W 1)))) (St64T 26 (Var 0) (Binary BAdd (Binary BAdd (Var 13) (Binary BMul (Var 3) (Const (W 2)))) (Const (W 1))) (Var 12))))
  (Seq (St64 1 (Binary BAdd (Const (W 26)) (Binary BAnd (Var 0) (Const (W 1)))) (Binary BAdd (Var 4) (Const (W 1)))) rest)))))))))).
Lemma layout : body (code CFVar) = Seq prelude (writeFvar (post CFVar)).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec U W len64.
Lemma room m u :
  U (count (constructorSchema CFVar) m u) < 67108864 ->
  U (count (constructorSchema CFVar) m u) <
    U (evalBin BShr (len64 m (tierA 25 u)) (W 1)) ->
  PushRoom (constructorSchema CFVar) m u.
Proof.
  intros Cap Room. split; [exact Cap|].
  rewrite shr_unsigned,one_unsigned in Room.
  change (U (count (constructorSchema CFVar) m u) <
    Z.shiftr (U (len64 m (tierA 25 u))) 1) in Room.
  rewrite Z.shiftr_div_pow2 in Room by lia.
  change (U (count (constructorSchema CFVar) m u) < U (len64 m (tierA 25 u))/2) in Room.
  pose proof (observed_length_le (tierA 25 u) m) as Length.
  pose proof (Z.div_mod (U (len64 m (tierA 25 u))) 2 ltac:(lia)) as Div.
  pose proof (Z.mod_pos_bound (U (len64 m (tierA 25 u))) 2 ltac:(lia)) as Mod.
  change (2*(U (count (constructorSchema CFVar) m u)+1) <=
    Z.of_nat (List.length (words m (tierA 25 u)))). lia.
Qed.

Local Ltac reduce H :=
  cbn [step evalE evalC evalCmp bind setHeap setLoc locals heap Nat.eqb] in H.
Local Ltac store_word H :=
  match type of H with
  | context [if bound ?idx ?xs then _ else _] =>
    destruct (bound idx xs); reduce H; [|discriminate]
  end.

Lemma write k rest s r t :
  locals s 0 = W 0 -> suffix CFVar rest = true ->
  step P (exec P k) (writeFvar rest) s = Ok (r,t) ->
  Added CFVar (heap s) (heap t) [locals s 1;locals s 2].
Proof.
  intros Tier Safe Run. unfold writeFvar in Run. reduce Run.
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [c|] eqn:Count;
    reduce Run; [|discriminate]
  end.
  destruct (U (W 67108864) <=? U c) eqn:Cap; reduce Run; [discriminate|].
  destruct (U (evalBin BShr (len64 (heap s) (tierA 25 (locals s 0))) (W 1)) <=? U c)
    eqn:Space; reduce Run; [discriminate|].
  destruct (U (len64 (heap s) (tierA 61 (locals s 0))) <=? U c);
    reduce Run; [discriminate|].
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [slots|] eqn:Header;
    reduce Run; [|discriminate]
  end.
  store_word Run. store_word Run.
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [offset|] eqn:Offset;
    reduce Run; [|discriminate]
  end.
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [generation|] eqn:Generation;
    reduce Run; [|discriminate]
  end.
  store_word Run. store_word Run. store_word Run.
  assert (C : count (constructorSchema CFVar) (heap s) (locals s 0) = c).
  { unfold count,readWord,getD. cbn [constructorSchema countAddress].
    cbn [evalBin] in Count. rewrite Count. reflexivity. }
  assert (Room : PushRoom (constructorSchema CFVar) (heap s) (locals s 0)).
  { apply room. rewrite C. apply Z.leb_gt in Cap. exact Cap.
    rewrite C. apply Z.leb_gt in Space. exact Space. }
  rewrite Tier in Room.
  match type of Run with
  | step _ _ _ ?mid = _ =>
    refine (AguaLPendingPinRecord.append CFVar k rest mid r t (heap s)
      [locals s 1;locals s 2] (locals s 3) (packKey (locals s 1) (locals s 2))
      _ Room eq_refl Safe Run)
  end.
  rewrite <- Tier,C.
  rewrite !words_set64_other in Offset by (intro Same; apply (f_equal arr) in Same; discriminate).
  rewrite !words_set64_other in Generation by (intro Same; apply (f_equal arr) in Same; discriminate).
  unfold appendRecord. cbn [writeRecord]. unfold address.
  cbn [constructorSchema recordWidth recordArray slotArray countAddress].
  rewrite add_zero. unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD.
  rewrite Offset,Generation. reflexivity.
Qed.

Theorem fvar_push : Writes CFVar.
Proof.
  intros k tail m r t Run. unfold Start in Run. rewrite layout in Run.
  cbn [step] in Run.
  destruct (bind_ok Run) as [[fl pre] [First Rest]].
  destruct (metadata_frame _ _ _ _ _ _ checked First) as [Signal [Heap Locals]].
  subst fl.
  pose proof (write k (post CFVar) pre r t
    (Locals 0%nat ltac:(lia)) (safe CFVar (or_introl eq_refl)) Rest) as Add.
  rewrite Heap,(Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)) in Add.
  exact Add.
Qed.

End AguaLPendingPinFvar.
Print Assumptions AguaLPendingPinFvar.checked
  AguaLPendingPinFvar.layout
  AguaLPendingPinFvar.room
  AguaLPendingPinFvar.write
  AguaLPendingPinFvar.fvar_push.
