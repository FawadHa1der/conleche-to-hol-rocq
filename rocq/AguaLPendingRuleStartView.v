(** A guarded ls_node supplies the input to pool_copy. Writes to IW
    preserve the pool and leave the cursor unchanged. Even an alias
    between two destinations would preserve the narrow-word bound. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaPoolReadback AguaLArenaWriteRecord AguaLArenaWriteRecordValue
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLIwAlloc AguaLPendingBlockRecord
  AguaLPendingTempListRead AguaLPendingTempHandles AguaLPendingTempLookup
  AguaLPendingTempListScratchIwVector AguaLPendingBasisWidth
  AguaCheckerSourcePart041 AguaCheckerSourcePart052.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPoolReadback AguaLArenaWriteRecord AguaLArenaWriteRecordValue
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartView.
Local Notation P := AguaCheckerSourceProgram.

Local Notation Low := AguaLPendingTempHandles.Low.
Local Notation Span := AguaLPendingTempLookup.Span.
Local Notation Vector := AguaLPendingTempListScratchIwVector.Vector.
Lemma copy_code : lookup P "pool_copy" = Some AguaCheckerSourceFn1313.
Proof. reflexivity. Qed.
Lemma view_code : lookup P "view_ls" = Some AguaCheckerSourceFn1691.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Definition Kept m t := forall a, Low (cell m a) -> Low (cell t a).
Lemma same m a x v src n :
  a <> 0%nat -> Span m src n -> Span (set64 m (tier0 a) x v) src n.
Proof.
  intros Different Before j h Inside Load.
  unfold AguaLPendingTempLookup.cell, ld64 in Load.
  rewrite words_set64_other in Load by (unfold tierA,tier0;congruence).
  exact (Before _ _ Inside Load).
Qed.
Local Opaque ld64.
Theorem copy k dst src n m vs t :
  run P k "pool_copy" [dst;src;n] m = Ok (vs,t) ->
  Span m src n -> U dst + U n <= top m -> top m < wordModulus ->
  top t = top m /\ Kept m t /\ Vector t dst n.
Proof.
  revert dst src n m vs t.
  induction k as [|k IH]; intros dst src n m vs t Run Data End Safe;
    destruct (@invoke_body _ _ _ _ _ _ _ _ copy_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1313 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    split; [reflexivity|]. split; [intros a Small; exact Small|].
    apply X64Words.eqb_spec in Empty. subst n. intros j Bad. rewrite zero_unsigned in Bad. lia.
  - pose proof (proj1 (X64Words.eqb_false _ _) Empty) as Nonempty.
    pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
    pose proof (U_range (sub n (W 1))) as Range.
    lazymatch type of Body with
    | context [ld64 ?mem ?ar ?i] =>
      destruct (ld64 mem ar i) as [v|err] eqn:Load; reduce_body Body; [|discriminate]
    end.
    change (AguaLPendingTempLookup.cell m src = Ok v) in Load.
    destruct (bound dst (words m (tier0 200))) eqn:Write; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run P k "pool_copy"
      [add dst (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 200) dst v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    assert (Inc : U (add dst (W 1)) = U dst + 1) by (apply offset; lia).
    pose proof (AguaLPendingTempLookup.head _ _ _ _ Data Nonempty Load) as Head.
    pose proof (same m 200 dst v _ _ ltac:(discriminate)
      (AguaLPendingTempLookup.tail _ _ _ Data Nonempty)) as Still.
    destruct (IH _ _ _ _ _ _ Tail Still ltac:(rewrite write_top; lia)
      ltac:(rewrite write_top; exact Safe)) as [Top [Keep RowsTail]].
    rewrite write_top in Top. split; [exact Top|]. split.
    + intros a Before. apply Keep. unfold cell. rewrite read_word_set64.
      match goal with
      | |- Low (if ?b then _ else _) => destruct b; [exact Head|exact Before]
      end.
    + intros j Index. destruct (Z.eq_dec j 0) as [->|Pos].
      * rewrite add_zero. split;[lia|]. apply Keep. unfold cell.
        now rewrite read_word_here by exact Write.
      * pose proof (RowsTail (j-1) ltac:(lia)) as Row.
        rewrite add_assoc,add_word_constants in Row. replace (1+(j-1)) with j in Row by lia.
        exact Row.
Qed.
Lemma allocation k n m vs t src :
  run P k "iw_alloc" [n] m = Ok (vs,t) ->
  Span m src n -> Span t src n.
Proof.
  intros Call Data.
  destruct (AguaLIwAlloc.iw_alloc_execution P k "iw_alloc"
    (State m (localsInit [])) n vs (State t (localsInit []))
    iw_alloc_code (from_run _ _ _ _ _ _ Call)) as (base & _ & _ & Last & _).
  apply (f_equal heap) in Last. cbn [heap] in Last. subst t.
  exact (same m 1 (W 200) (add base n) src n ltac:(discriminate) Data).
Qed.
Theorem view k h m vs t :
  run P k "view_ls" [h] m = Ok (vs,t) ->
  AguaLPendingTempListRead.Lists m -> Vector t (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  intros Run Lists.
  destruct (@invoke_body _ _ _ _ _ _ _ _ view_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1691 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "ls_node" [h] m) as [[os mid]|err] eqn:Node;reduce_body Body;[|discriminate].
  destruct (AguaLPendingTempListRead.read k (State m (localsInit [])) h os (State mid (localsInit []))
    Lists (from_run _ _ _ _ _ _ Node))
    as [Same Data]. apply (f_equal heap) in Same. cbn [heap] in Same,Data. subst mid.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "iw_alloc" [hd (W 0) (tl os)] m)
    as [[ptr next]|err] eqn:Alloc;reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "pool_copy" [hd (W 0) ptr;hd (W 0) os;hd (W 0) (tl os)] next)
    as [[rs out]|err] eqn:Copied;reduce_body Body;[|discriminate].
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  rewrite Result. cbn [retVal hd tl].
  destruct (alloc _ _ _ _ _ Alloc) as (Base & Safe & Bump & _).
  exact (proj2 (proj2 (copy _ _ _ _ _ _ _ Copied
    (allocation _ _ _ _ _ _ Alloc Data) ltac:(lia) ltac:(lia)))).
Qed.
End AguaLPendingRuleStartView.
