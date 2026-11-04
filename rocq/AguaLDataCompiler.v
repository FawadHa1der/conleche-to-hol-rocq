(** Structural refinement of every recursively nested DataStatement. This
    theorem has no compiled-body hypotheses: the real sequence/conditional
    instructions, all scalar store selectors, scans, copies and bounds exits are
    proved from WF, the actual optimized temporary demand and MemoryState. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF
  AguaLMemoryState AguaLMemoryLocals AguaLMemoryStores AguaLMemoryTierStores AguaLMemoryContext AguaLNormalStatement
  AguaLIfCommand AguaLMemoryIf AguaLDataStatements AguaLMemoryCopy64 AguaLMemoryCopy8w.
Import ListNotations AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompilerWF
  AguaLMemoryState AguaLMemoryLocals AguaLMemoryStores AguaLMemoryTierStores AguaLMemoryContext AguaLNormalStatement
  AguaLIfCommand AguaLMemoryIf AguaLDataStatements AguaLMemoryCopy64 AguaLMemoryCopy8w.
Set Implicit Arguments.
Module AguaLDataCompiler.
Theorem data_statement_refines s : DataStatement s -> forall c t path p fuel w l d budget,
  MemoryState c t w l d budget -> stmtWF p (localsCount c) t s=true ->
  (tempsS (allocation c) (resultCount c) s<=budget)%nat -> NormalRefines c t path p fuel w l d budget s.
Proof.
  intro Data; induction Data; intros c t path p fuel w l d budget State WF Bound.
  - apply memory_skip,State.
  - eapply memory_assignment; eauto.
  - eapply memory_byte_store; eauto.
  - eapply memory_word_store; eauto.
  - eapply memory_tier_store; eauto.
  - eapply memory_packed_store; eauto.
  - eapply memory_global_store; eauto.
  - eapply memory_scan; eauto.
  - eapply memory_copy64; [exact State|exact (memory_layout State)|exact WF|exact Bound].
  - eapply memory_copy8w; [exact State|exact (memory_layout State)|exact WF|exact Bound].
  - cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [WA WB]; cbn [tempsS] in Bound.
    eapply memory_sequence.
    + apply data_statement_no_tail,Data1.
    + apply data_statement_signal,Data2.
    + eapply IHData1; [exact State|exact WA|lia].
    + intros mid u Memory; eapply IHData2; [exact Memory|exact WB|cbn [allocation resultCount withFacts]; lia].
  - cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[WC WA] WB]; cbn [tempsS] in Bound.
    eapply memory_if; [exact State|apply data_statement_no_abort,Data1|exact WC|lia| |].
    + intros []; apply data_statement_signal; assumption.
    + intros [] u Memory; [eapply IHData1|eapply IHData2]; try exact Memory; try assumption;
        cbn [branchContext allocation resultCount withFacts]; lia.
Qed.
Print Assumptions data_statement_refines.
End AguaLDataCompiler.
