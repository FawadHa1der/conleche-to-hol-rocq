(** Success/error correspondence between the source Copy64 step and its
    exact compiled instructions. The success relation covers all word
    arrays and the concrete frame; other heap objects use that frame. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64ExitHoare AguaL AguaLCompileExpr AguaLHeapView
  AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLWordArrays AguaLBulkCopyStep AguaLCopySavedInvariant
  AguaLCopy64Command AguaLCopy64Errors.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64ExitHoare AguaLCompileExpr AguaLHeapView
  AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLWordArrays AguaLBulkCopyStep AguaLCopySavedInvariant
  AguaLCopy64Command AguaLCopy64Errors.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopy64Refinement.
Record Copy64Evaluated l da di sa si n ad ai asrc aj count : Prop := {
  c64_eval_dest : AguaL.evalWarr da l=AguaL.Ok ad;
  c64_eval_index : AguaL.evalE di l=AguaL.Ok ai;
  c64_eval_source : AguaL.evalWarr sa l=AguaL.Ok asrc;
  c64_eval_start : AguaL.evalE si l=AguaL.Ok aj;
  c64_eval_count : AguaL.evalE n l=AguaL.Ok count
}.
Lemma copy64_step_evaluated p run l da di sa si n ad ai asrc aj count :
  Copy64Evaluated l da di sa si n ad ai asrc aj count ->
  AguaL.step p run (AguaL.Copy64 da di sa si n) l=
    if (U ai+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))) &&
       (U aj+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) asrc)))
    then AguaL.Ok (AguaL.Normal,AguaL.setHeap l (AguaL.copy64 (AguaL.heap l) ad ai asrc aj (Z.to_nat (U count))))
    else AguaL.Error AguaL.OutOfBounds.
Proof.
  intros [DA DI SA SI N]; cbn [AguaL.step]; rewrite DA; cbn [AguaL.bind]; rewrite DI; cbn [AguaL.bind];
    rewrite SA; cbn [AguaL.bind]; rewrite SI; cbn [AguaL.bind]; rewrite N; reflexivity.
Qed.
Definition Copy64Frame c w d ad ai count := FullFrame copyStepRegs
  (union (region (addr d (tmp (exprContext c) 0)) 8) (region (wordPointer (wordBase w ad) ai) (8*Z.to_nat (U count)))) d.
Theorem compile_copy64_result c path p run w l da di sa si n d ad ai asrc aj count : AllocationGood c ->
  Copy64Evaluated l da di sa si n ad ai asrc aj count ->
  WordSetupInputs c w l d sa si n asrc aj count -> WordSetupInputs c w l d da di n ad ai count ->
  WordArraysAt (wordBase w) (AguaL.heap l) (dmem d) -> WordArraysFit (AguaL.heap l) ->
  WordArraysSeparated (wordBase w) (AguaL.heap l) ->
  WordArraysAway (wordBase w) (AguaL.heap l) (addr d (tmp (exprContext c) 0)) ->
  (exists old,load 8 (dmem d) (addr d (tmp (exprContext c) 0))=Some old) ->
  U (wordPointer (wordBase w asrc) aj)+8*U count<wordModulus ->
  match AguaL.step p run (AguaL.Copy64 da di sa si n) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Copy64 da di sa si n)) (fun t=>t=d)
        (fun t=>WordArraysAt (wordBase w) (AguaL.heap l') (dmem t) /\ Copy64Frame c w d ad ai count t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Copy64 da di sa si n)) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros Good Eval Source Dest Arrays Fit Sep Away Owned EndFit; rewrite (copy64_step_evaluated p run Eval).
  destruct ((U ai+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))) &&
    (U aj+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) asrc)))) eqn:Bound; split; [reflexivity| |reflexivity|].
  - apply andb_true_iff in Bound; destruct Bound as [DB SB]; apply Z.leb_le in DB,SB.
    eapply triple_weaken; [intros t Eq; exact Eq| |apply (@copy64Code_correct c path w l da di sa si n d ad ai asrc aj count);
      [exact Good|apply word_inputs_bound; assumption|apply word_inputs_bound; assumption|exact Arrays|exact Fit|exact Sep|exact Away|exact Owned|exact EndFit]].
    intros t Result; split; [exact (copy64_arrays Result)|exact (copy64_frame Result)].
  - apply andb_false_iff in Bound; apply (@copy64Code_error c path w l da di sa si n d ad ai asrc aj count);
      [exact Good|exact Source|exact Dest|].
    destruct Bound as [DB|SB]; [right; apply Z.leb_gt,DB|left; apply Z.leb_gt,SB].
Qed.
Print Assumptions compile_copy64_result.
End AguaLCopy64Refinement.
