(** Full stack-based Return path: source arguments are evaluated into stack
    slots, loadRes fills the concrete result ABI, and execution branches to
    this function's actual return label. retDirect's selector stays explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64MemoryOwnership X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  X64BranchHoare X64JumpHoare X64ExitHoare AguaL AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLArgsContract AguaLArgsCorrect AguaLArgsErrors AguaLResultsContract AguaLLoadResults.
Import ListNotations X64Words X64 X64Parse X64MemoryOwnership X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  X64BranchHoare X64JumpHoare X64ExitHoare AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLArgsContract AguaLArgsCorrect AguaLArgsErrors AguaLResultsContract AguaLLoadResults.
Set Implicit Arguments.
Module AguaLReturnFallback.
Lemma evalArgs_length es l vs : AguaL.evalArgs es l=AguaL.Ok vs -> List.length vs=List.length es.
Proof.
  revert vs; induction es as [|e es IH]; intros vs E; cbn [AguaL.evalArgs] in E.
  - inversion E; reflexivity.
  - destruct (AguaL.evalE e l); [|discriminate]; cbn [AguaL.bind] in E.
    destruct (AguaL.evalArgs es l) as [values|err] eqn:Es; [|discriminate].
    inversion E; subst vs; cbn [List.length]; f_equal; apply IH; reflexivity.
Qed.
Lemma result_layout_frame c d t k limit A B : ResultLayout c d k limit -> FullFrame A B d t ->
  ~A RSP -> ~A R15 -> Keeps d t -> ResultLayout c t k limit.
Proof.
  intros Layout F SP Table K; constructor.
  - intros j J; rewrite (result_addr_frame c _ F Table); eapply ownership_load; [exact K|eapply result_owned; [exact Layout|exact J]].
  - intros j q J Q Neq b B0; rewrite !(result_addr_frame c _ F Table); eapply result_disjoint; eauto.
  - intros j q J Q b B0; rewrite (result_addr_frame c _ F Table),(result_tmp_frame c _ F SP); eapply result_input_disjoint; eauto.
Qed.
Definition ReturnPre c w l d es budget := ArgsPre (exprContext c) w l d 0 es budget /\ ResultLayout c d (List.length es) (resultCount c).
Definition returnRegs c := regUnion (fun r=>In r (pool c)) (regUnion scratch (resultRegisters 0 (resultCount c))).
Definition returnMem c d es := union (argsRegion (exprContext c) d 0 es) (resultMemory c d 0 (resultCount c)).
Record ReturnResult c d es vs t : Prop := {
  return_frame : FullFrame (returnRegs c) (returnMem c d es) d t;
  return_values : forall j,(j<resultCount c)%nat -> ResultAt c t j (nth j vs (W 0))
}.
Definition returnStackValues c es := compileArgs c 0 es++loadRes c (List.length es) 0 (resultCount c).
Lemma return_fallback_factor c path es : retDirect c es (resultCount c)=None ->
  compileS c path (AguaL.Return es)=returnStackValues c es++[Instruction (Jump (returnLabel c))].
Proof. intro Direct; cbn [compileS]; rewrite Direct; reflexivity. Qed.
Theorem returnStackValues_correct c w l d es vs budget : AguaL.evalArgs es l=AguaL.Ok vs -> ReturnPre c w l d es budget ->
  Triple (returnStackValues c es) (fun t=>t=d) (fun t=>ReturnResult c d es vs t).
Proof.
  intros Eval [Args Layout]; pose proof (@evalArgs_length es l vs Eval) as Length.
  unfold returnStackValues; eapply triple_bind with (Q:=fun t=>ArgsResult (exprContext c) d 0 es vs t /\ Keeps d t).
  - eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|eapply compileArgs_correct; [exact Eval|exact Args]].
  - intros ds [Result K].
    assert (F : FullFrame scratch (argsRegion (exprContext c) d 0 es) d ds) by (apply full_from_memory; [auto|exact (args_frame Result)]).
    assert (Pre : LoadResultsPre c ds vs (resultCount c)).
    { split; [exact (args_values Result)|rewrite Length; eapply result_layout_frame;
        [exact Layout|exact F|unfold scratch; intuition discriminate|unfold scratch; intuition discriminate|exact K]]. }
    rewrite <-Length; eapply triple_weaken; [intros t Eq; exact Eq| |eapply loadRes_correct with (limit:=resultCount c); [lia|exact Pre]].
    intros t Loaded; constructor.
    + eapply full_weaken; [| |eapply full_trans; [exact F|exact (results_frame Loaded)]].
      * intros r R; right; exact R.
      * intros q [Q|[j [J [Big R]]]]; [left; exact Q|right; exists j; repeat split; try lia].
        rewrite (result_addr_frame c _ F ltac:(unfold scratch; intuition discriminate)) in R; exact R.
    + intros j J; apply (results_values Loaded); lia.
Qed.
Theorem compile_return_fallback c w l d path es vs budget : retDirect c es (resultCount c)=None ->
  AguaL.evalArgs es l=AguaL.Ok vs -> ReturnPre c w l d es budget ->
  BranchTriple (compileS c path (AguaL.Return es)) (returnLabel c) true (fun t=>t=d) (fun t=>ReturnResult c d es vs t).
Proof.
  intros Direct Eval P; rewrite (@return_fallback_factor c path es Direct).
  eapply triple_branch; [eapply returnStackValues_correct; [exact Eval|exact P]|apply jump_branch].
Qed.
Theorem compile_return_fallback_error c w l d path es err budget : retDirect c es (resultCount c)=None ->
  AguaL.evalArgs es l=AguaL.Error err -> ReturnPre c w l d es budget ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Return es)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Direct Error [Args Layout]; split; [eapply evalArgs_error_is_bounds; exact Error|].
  rewrite (@return_fallback_factor c path es Direct); apply exits_suffix; unfold returnStackValues; apply exits_suffix;
    eapply compileArgs_error; [exact Error|exact Args].
Qed.
Print Assumptions compile_return_fallback.
Print Assumptions compile_return_fallback_error.
End AguaLReturnFallback.
