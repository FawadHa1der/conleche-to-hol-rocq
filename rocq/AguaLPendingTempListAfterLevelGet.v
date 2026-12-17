(** Both actual level_get branches return a 32-bit handle. In the
    sparse case the checked load uses the fourth cell even when the
    slot is arbitrary. The only input to the public result is the
    concrete loaded call path and the invocation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaHandleBitOps AguaLArenaMemoGeometry AguaLArenaMemory AguaLFrontIdGet
  AguaLProtectedArray AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingExprRows AguaLPendingPinReadLevel AguaLPendingTempHandles
  AguaLPendingTempListAfterColumn AguaLPendingTempListAfterReachColumn
  AguaCheckerSourcePart028 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaHandleBitOps AguaLArenaMemoGeometry AguaLArenaMemory AguaLFrontIdGet
  AguaLProtectedArray AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempHandles AguaLPendingTempListAfterColumn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterLevelGet.
Local Notation P := AguaCheckerSourceProgram.
Lemma code : lookup P "level_get" = Some AguaCheckerSourceFn0905.
Proof. reflexivity. Qed.
Lemma finder : ArrayClosed 73 (String.eqb "lsp_find") P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram U W exec invoke evalBin add mul ld64.
Lemma packed w i : Low (half32 w i).
Proof.
  unfold Low,half32. destruct (Z.eqb (U i mod 2) 0).
  - pose proof (Z.mod_pos_bound (U w) 4294967296 ltac:(lia)) as Half.
    rewrite word_constant_value by (unfold wordModulus;lia). lia.
  - pose proof (U_range w) as Range. unfold wordModulus in Range.
    assert (Half : 0 <= U w / 4294967296 < 4294967296).
    { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
    rewrite word_constant_value by (unfold wordModulus;lia). lia.
Qed.
Lemma result k e s r t :
  step P (exec P k) (Return [e]) s = Ok (r,t) ->
  (forall v, evalE e s = Ok v -> Low v) -> Low (hd (W 0) (retVal r)).
Proof.
  intros Run Read. cbn [step evalArgs] in Run.
  destruct (bind_ok Run) as [vs [Args Done]].
  destruct (bind_ok Args) as [v [Eval Rest]]. cbn [bind] in Rest.
  injection Rest as Same. subst vs. injection Done as Flag Last. subst r.
  exact (Read _ Eval).
Qed.
Lemma branches k s r t :
  Column (heap s) -> step P (exec P k) (body AguaCheckerSourceFn0905) s = Ok (r,t) ->
  Low (hd (W 0) (retVal r)).
Proof.
  intros Start Run. cbn [body AguaCheckerSourceFn0905] in Run.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Run eq_refl) as [[_ Dense]|[_ Sparse]].
  - apply (result _ _ _ _ _ Dense). intros v Eval. cbn [evalE bind] in Eval.
    unfold ld32 in Eval. destruct (bind_ok Eval) as [w [_ End]]. injection End as Eq.
    subst v. apply packed.
  - destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Sparse) as [_ Tail].
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Tail) as (u & Find & Check).
    destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Check) as [_ ReturnValue].
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Find)
      as (args & replies & mid & _ & Call & Last).
    assert (Current : Column (heap u)).
    { subst u. rewrite setLocs_heap. apply (AguaLPendingTempListAfterColumn.frame (heap s));[|exact Start].
      exact (call_array_preserved 73 (String.eqb "lsp_find") P k "lsp_find" args s replies mid finder eq_refl Call (tier0 73) eq_refl). }
    apply (result _ _ _ _ _ ReturnValue). intros v Eval.
    change (ld64 (heap u) (tier0 73) (memoAddress (locals u 2) 3) = Ok v) in Eval.
    rewrite <- (front_id_ld64 _ _ _ _ Eval). apply Current.
Qed.
Theorem read k xs s vs t : Column (heap s) ->
  invoke P (exec P k) "level_get" xs s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros Start Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & last & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  exact (branches k (State (heap s) (localsInit xs)) r last Start Body).
Qed.
Theorem loaded_read input pins fuel owner k outputs args xs s vs t :
  site fuel (loaded input pins) owner (Datatypes.S k) (Call outputs "level_get" args) s ->
  invoke P (exec P k) "level_get" xs s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros Path Run. apply (read k xs s vs t);[|exact Run].
  apply (AguaLPendingTempListAfterReachColumn.loaded_column _ _ _ _ _ _ _ Path).
  pose proof (AguaLPendingTempListAfterReachColumn.shape _ _ _ _ _ _ Path) as Tree.
  change (negb (AguaLPendingTempListAfterReachColumn.special owner) = true) in Tree.
  exact (proj1 (negb_true_iff _) Tree).
Qed.
End AguaLPendingTempListAfterLevelGet.
Print Assumptions AguaLPendingTempListAfterLevelGet.packed
  AguaLPendingTempListAfterLevelGet.read AguaLPendingTempListAfterLevelGet.loaded_read.
