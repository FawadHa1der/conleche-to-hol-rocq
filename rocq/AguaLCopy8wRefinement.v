(** Source Copy8W step success/error correspondence for its exact compiled
    instructions, covering array and ROM sources and all word arrays. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64ExitHoare AguaL AguaLArrayMemory AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLWordArrays AguaLCopyByteArrays AguaLCopySavedInvariant
  AguaLCopy64Errors AguaLCopy64Refinement AguaLBulkByteSetup AguaLCopy8wCommand AguaLCopy8wErrors.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64ExitHoare AguaLArrayMemory AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLWordArrays AguaLCopyByteArrays AguaLCopySavedInvariant
  AguaLCopy64Errors AguaLCopy64Refinement AguaLBulkByteSetup AguaLCopy8wCommand AguaLCopy8wErrors.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopy8wRefinement.
Record Copy8wEvaluated l da di si n ad ai aj count : Prop := {
  c8w_eval_dest : AguaL.evalWarr da l=AguaL.Ok ad;
  c8w_eval_index : AguaL.evalE di l=AguaL.Ok ai;
  c8w_eval_start : AguaL.evalE si l=AguaL.Ok aj;
  c8w_eval_count : AguaL.evalE n l=AguaL.Ok count
}.
Lemma copy8w_step_evaluated p run l da di s si n ad ai aj count : Copy8wEvaluated l da di si n ad ai aj count ->
  AguaL.step p run (AguaL.Copy8W da di s si n) l=
    if (U ai+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))) && (U aj+U count<=?sourceLength l s)
    then AguaL.Ok (AguaL.Normal,AguaL.setHeap l (AguaL.copy8w (AguaL.heap l) ad ai (AguaL.src8 (AguaL.heap l) s) aj (Z.to_nat (U count))))
    else AguaL.Error AguaL.OutOfBounds.
Proof.
  intros [DA DI SI N]; cbn [AguaL.step]; rewrite DA; cbn [AguaL.bind]; rewrite DI; cbn [AguaL.bind];
    rewrite SI; cbn [AguaL.bind]; rewrite N; reflexivity.
Qed.
Theorem compile_copy8w_result c path p run w l da di s si n d ad ai aj count : AllocationGood c ->
  Copy8wEvaluated l da di si n ad ai aj count ->
  ByteSetupInputs c w l d s si n aj count -> WordSetupInputs c w l d da di n ad ai count ->
  WordArraysAt (wordBase w) (AguaL.heap l) (dmem d) -> WordArraysFit (AguaL.heap l) ->
  WordArraysSeparated (wordBase w) (AguaL.heap l) ->
  WordArraysAway (wordBase w) (AguaL.heap l) (addr d (tmp (exprContext c) 0)) ->
  bytesSafe (region (addr d (tmp (exprContext c) 0)) 8) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s) ->
  BytesWordsSeparated (wordBase w) (AguaL.heap l) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s) ->
  (exists old,load 8 (dmem d) (addr d (tmp (exprContext c) 0))=Some old) ->
  U (bytePointer (sourceBaseWord (exprContext c) w d s) aj)+U count<wordModulus ->
  match AguaL.step p run (AguaL.Copy8W da di s si n) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Copy8W da di s si n)) (fun t=>t=d)
        (fun t=>WordArraysAt (wordBase w) (AguaL.heap l') (dmem t) /\ Copy64Frame c w d ad ai count t /\
          BytesAt (dmem t) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s))
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Copy8W da di s si n)) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros Good Eval Source Dest Arrays Fit Sep Away Safe Apart Owned EndFit; rewrite (copy8w_step_evaluated p run s Eval).
  destruct ((U ai+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))) && (U aj+U count<=?sourceLength l s)) eqn:Bound;
    split; [reflexivity| |reflexivity|].
  - apply andb_true_iff in Bound; destruct Bound as [DB SB]; apply Z.leb_le in DB,SB.
    eapply triple_weaken; [intros t Eq; exact Eq| |apply (@copy8wCode_correct c path w l da di s si n d ad ai aj count);
      [exact Good|exact Source|exact SB|apply word_inputs_bound; assumption|exact Arrays|exact Fit|exact Sep|exact Away|exact Safe|exact Apart|exact Owned|exact EndFit]].
    intros t Result; split; [exact (copy8w_arrays Result)|split; [exact (copy8w_frame Result)|exact (copy8w_bytes Result)]].
  - apply andb_false_iff in Bound; apply (@copy8wCode_error c path w l da di s si n d ad ai aj count);
      [exact Good|exact Source|exact Dest|].
    destruct Bound as [DB|SB]; [right; apply Z.leb_gt,DB|left; apply Z.leb_gt,SB].
Qed.
Print Assumptions compile_copy8w_result.
End AguaLCopy8wRefinement.
