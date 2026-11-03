(** The complete emitted St8 command: operand evaluation, checked one-byte
    store, updated source-array representation, and failure to ca_error.
    The postcondition includes the concrete frame so other separated heap
    objects can be carried by command composition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64ExitHoare AguaL AguaLCompilerLeaf
  AguaLCompileExpr AguaLArrayMemory AguaLHeapView AguaLErrorFacts AguaLBoundsOnly AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLHeapWrites AguaLEvalStore.
Import ListNotations X64Words X64 X64Hoare X64Frames X64ExitHoare AguaLCompilerLeaf
  AguaLCompileExpr AguaLArrayMemory AguaLHeapView AguaLErrorFacts AguaLBoundsOnly
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLHeapWrites AguaLEvalStore.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLByteCommand.
Lemma getZ_exists_bound A (xs : list A) i : 0<=i<Z.of_nat (List.length xs) -> exists v,AguaL.getZ xs i=Some v.
Proof. intro Bound; destruct (AguaL.getZ xs i) eqn:E; [eauto|]; pose proof (@getZ_none_bound A xs i ltac:(lia) E); lia. Qed.
Definition BytePre c w l d a i e budget := PairPre c w l d i e budget /\
  ByteFacts (exprContext c) w l d a /\ ByteSafe (exprContext c) w l d a (pairRegion c d i e).
Definition ByteSeparated c w d a j :=
  wordSafe (region (targetWord ByteStore (byteBase w a) j) 1) (descriptor d (tByteLength (tab c) a)) /\
  wordSafe (region (targetWord ByteStore (byteBase w a) j) 1) (descriptor d (tByteBase (tab c) a)).
Record ByteResult c w l d a i e j v t : Prop := {
  byte_result_array : ByteFacts (exprContext c) w (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a j v)) t a;
  byte_result_frame : Frame (union (pairRegion c d i e) (region (targetWord ByteStore (byteBase w a) j) 1)) d t
}.
Theorem compile_st8_correct c w l d path a i e j v budget :
  AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  U j<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)) ->
  BytePre c w l d a i e budget -> ByteSeparated c w d a j ->
  Triple (compileS c path (AguaL.St8 a i e)) (fun t=>t=d) (fun t=>ByteResult c w l d a i e j v t).
Proof.
  intros I E Bound [P [Bytes Safe]] [SL SB].
  change (Triple (evalStore c i e++checkedStore ByteStore (slot R15 (tByteLength (tab c) a)) (slot R15 (tByteBase (tab c) a)))
    (fun t=>t=d) (fun t=>ByteResult c w l d a i e j v t)).
  eapply AguaLGenContract.triple_bind; [exact (@evalStore_correct c w l i e d j v budget I E P)|].
  intros mid Pair; pose proof (byteFacts_frame Bytes Safe (pair_frame Pair)) as MidBytes.
  destruct (getZ_exists_bound (AguaL.bytes (AguaL.heap l) a) (i:=U j) ltac:(pose proof (U_range j); lia)) as [old Old].
  assert (Owned : load 1 (dmem mid) (targetWord ByteStore (byteBase w a) (regs mid RAX))=Some (UB old)).
  { rewrite (pair_index Pair),target_byte; apply byte_array_read with (xs:=AguaL.bytes (AguaL.heap l) a); [exact (byteContents MidBytes)|exact Old]. }
  eapply triple_weaken with (Q:=fun t=>StoreOutcome ByteStore (byteBase w a) mid t); [intros t Eq; exact Eq| |].
  - intros out Store; constructor.
    + eapply byteFacts_stored; [exact MidBytes|exact (pair_index Pair)|exact (pair_value Pair)|pose proof (U_range j); lia|exact Store| |].
      * change (wordSafe (region (targetWord ByteStore (byteBase w a) j) 1) (descriptor mid (tByteLength (tab c) a))); rewrite (descriptor_frame (tByteLength (tab c) a) (pair_frame Pair)); exact SL.
      * change (wordSafe (region (targetWord ByteStore (byteBase w a) j) 1) (descriptor mid (tByteBase (tab c) a))); rewrite (descriptor_frame (tByteBase (tab c) a) (pair_frame Pair)); exact SB.
    + pose proof (stored_scratch Store) as SF; rewrite (pair_index Pair) in SF; eapply frame_trans; [exact (pair_frame Pair)|exact SF].
  - eapply checkedStore_correct; [exact (byteLengthReads MidBytes)|pose proof (byteLengthFits MidBytes); lia|rewrite (pair_index Pair); exact Bound|
      exact (byteBaseReads MidBytes)|exact Owned].
Qed.
Theorem compile_st8_error c w l d path a i e budget p run err :
  AguaL.step p run (AguaL.St8 a i e) l=AguaL.Error err -> BytePre c w l d a i e budget ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St8 a i e)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error [P [Bytes Safe]]; cbn [AguaL.step] in Error.
  change (err=AguaL.OutOfBounds /\ Exits (evalStore c i e++checkedStore ByteStore (slot R15 (tByteLength (tab c) a))
    (slot R15 (tByteBase (tab c) a))) "ca_error"%string (fun t=>t=d)).
  destruct (AguaL.evalE i l) as [j|ei] eqn:I.
  - destruct (AguaL.evalE e l) as [v|ee] eqn:E.
    + cbn [AguaL.bind] in Error; unfold AguaL.bound in Error.
      destruct (U j <? Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))) eqn:Bound; [discriminate|].
      inversion Error; subst err; split; [reflexivity|].
      eapply exits_prefix; [exact (@evalStore_correct c w l i e d j v budget I E P)|].
      intros mid Pair; pose proof (byteFacts_frame Bytes Safe (pair_frame Pair)) as MidBytes.
      eapply checkedStore_error; [exact (byteLengthReads MidBytes)|pose proof (byteLengthFits MidBytes); lia|].
      rewrite (pair_index Pair); apply Z.ltb_ge,Bound.
    + cbn [AguaL.bind] in Error; inversion Error; subst err; split; [eapply evalE_error_is_bounds,E|].
      apply exits_suffix; eapply evalStore_error; [rewrite I,E; reflexivity|exact P].
  - cbn [AguaL.bind] in Error; inversion Error; subst err; split; [eapply evalE_error_is_bounds,I|].
    apply exits_suffix; eapply evalStore_error; [rewrite I; reflexivity|exact P].
Qed.
Print Assumptions compile_st8_correct.
Print Assumptions compile_st8_error.
End AguaLByteCommand.
