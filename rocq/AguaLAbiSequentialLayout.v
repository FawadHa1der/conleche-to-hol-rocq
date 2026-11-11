(** Construct the complete phase-B physical layout from the exact upstream
    table/parameter checks and the nonwrapping region. Live array separation
    is inherited through the proved output/header slot reindexing. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialIndex
  AguaLAbiSequentialEmbedding AguaLAbiSequentialEndpoint AguaLAbiSequentialMinimum.
Import X64Words AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiSequential
  AguaLAbiSequentialFacts AguaLAbiSequentialIndex AguaLAbiSequentialEmbedding AguaLAbiSequentialEndpoint AguaLAbiSequentialMinimum.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialLayout.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem seq_layout_correct t base out hdrf ctlf hw : abiTabOk t=true ->
  seqParamsOk t out hdrf ctlf hw=true -> (Z.of_nat (base+abiNeed t)<wordModulus)%Z ->
  LayoutOk (seqLayout t base out hdrf ctlf hw).
Proof.
  intros Check Params Fit.
  assert (Positive:(0<wordModulus)%Z) by (unfold wordModulus; lia).
  assert (Geometry:AbiGeom t base (abiNeed t) 0 0 0 0).
  { constructor; try lia; intros x H; lia. }
  pose proof (@abi_layout_correct t base (abiNeed t) 0 0 0 0 Check Geometry) as Old.
  constructor.
  - exact (layout_table_end Old).
  - exact (layout_stack_end Old).
  - exact (layout_stack_order Old).
  - intros p P; eapply seq_array_endpoint; eassumption.
  - intros x At; exact (@layout_table_stack _ Old x At).
  - intros x At [p [P Array]].
    destruct (seq_live_array t base out hdrf ctlf hw p x Array) as [Low Empty].
    destruct (seq_source_bounds t out hdrf ctlf hw p Params Low P) as [_ Bound].
    apply (@layout_table_array _ Old x At); exists (seqSourceIndex t out hdrf p); split; [exact Bound|].
    eapply seq_array_embedding; eassumption.
  - intros x At [p [P Array]].
    destruct (seq_live_array t base out hdrf ctlf hw p x Array) as [Low Empty].
    destruct (seq_source_bounds t out hdrf ctlf hw p Params Low P) as [_ Bound].
    apply (@layout_stack_array _ Old x At); exists (seqSourceIndex t out hdrf p); split; [exact Bound|].
    eapply seq_array_embedding; eassumption.
  - intros p P q Q Other x AtP AtQ.
    destruct (seq_live_array t base out hdrf ctlf hw p x AtP) as [PLow PEmpty].
    destruct (seq_live_array t base out hdrf ctlf hw q x AtQ) as [QLow QEmpty].
    destruct (seq_source_bounds t out hdrf ctlf hw p Params PLow P) as [_ PBound].
    destruct (seq_source_bounds t out hdrf ctlf hw q Params QLow Q) as [_ QBound].
    assert (Apart:seqSourceIndex t out hdrf p<>seqSourceIndex t out hdrf q).
    { intro Equal; apply Other; eapply seq_source_injective; eassumption. }
    eapply (@layout_array_disjoint _ Old _ PBound _ QBound Apart x).
    + eapply seq_array_embedding; eassumption.
    + eapply seq_array_embedding; eassumption.
  - intros a Dom; eapply seq_array_minimum; eassumption.
  - intros a off Dom Relative; eapply seq_array_relative; eassumption.
Qed.
Print Assumptions seq_layout_correct.
End AguaLAbiSequentialLayout.
