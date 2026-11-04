(** Result-copy inputs follow from the concrete table/stack layout and the
    returned result ABI. In particular table results cannot alias caller
    local destinations, even when destination names repeat. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState
  AguaLTable AguaLResultsContract AguaLCopyResultsContract AguaLCallResults AguaLPhysicalReturn
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalResultRegions.
Import ListNotations X64Words X64 X64Memory X64Frames AguaLCompileContext AguaLLocalTarget AguaLLocalState
  AguaLTable AguaLResultsContract AguaLCopyResultsContract AguaLCallResults AguaLPhysicalReturn
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalResultRegions.
Set Implicit Arguments.
Module AguaLPhysicalCallResultsPre.
Lemma result_at_table c c' d j v : tab c=tab c' -> ResultAt c d j v -> ResultAt c' d j v.
Proof. intro T; unfold ResultAt,resultAddr; rewrite T; trivial. Qed.
Theorem physical_call_results_pre G c callee l d F xs vs : LayoutOk G ->
  tab c=projectTable (layoutTable G) -> tab callee=tab c -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d F -> SlotFit c F -> LocalsFit c -> allocation c=[] -> LocalsAt c l d ->
  (forall x,In x xs -> (x<localsCount c)%nat) -> (resultCount callee<=nres (layoutTable G))%nat ->
  ResultOut callee vs d -> CallResultsPre c l d xs vs (resultCount callee).
Proof.
  intros L Table CT R Bounds Slots Fit Alloc Locals Names Count [Length Results].
  split; [constructor|split; assumption].
  - exact Alloc.
  - exact Locals.
  - intros x X; apply Names; rewrite <-(firstn_skipn (resultCount callee) xs); apply in_or_app; left; exact X.
  - exact Fit.
  - intros j J; cbn [Nat.add]; eapply result_at_table; [exact CT|apply Results].
    rewrite length_firstn in J; lia.
  - intros x X j J Large b Byte Region.
    assert (Stack:InStack G (Z.to_nat (U (offset (resultAddr c d j) b)))).
    { eapply fit_local_stack with (x:=x); [exact L|exact Bounds|exact Slots|apply Names; rewrite <-(firstn_skipn (resultCount callee) xs); apply in_or_app; left; exact X|].
      unfold localRegion; rewrite Alloc; exact Region. }
    assert (Result:InResult G (Z.to_nat (U (offset (resultAddr c d j) b)))).
    { rewrite (@physical_result_addr G c d j Table R).
      apply (@result_region_addresses G j L); [rewrite length_firstn in J; pose proof (Nat.le_min_l (resultCount callee) (length xs)); lia|exists b; split; [exact Byte|reflexivity]]. }
    exact (@layout_table_stack G L _ (result_in_table Result) Stack).
Qed.
Print Assumptions physical_call_results_pre.
End AguaLPhysicalCallResultsPre.
