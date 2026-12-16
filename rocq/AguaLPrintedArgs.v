(** Identify the complete terminated strings in the actual argument
    registers of the selected PLT call. This statement says what a C
    library would be asked to print. It makes no assertion of IO success. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64OutputFrame
  X64OutputPaths X64OutputSteps X64OutputReason X64OutputTagged X64OutputTable
  X64OutputExecution X64OutputLiterals X64OutputData
  AguaLStatementContract AguaLAbortClass AguaLReasonWord AguaLSourceOutput.
Import ListNotations X64Words X64 X64ELFMapping X64OutputFrame X64OutputPaths
  X64OutputSteps X64OutputReason X64OutputTagged X64OutputTable X64OutputExecution
  X64OutputLiterals X64OutputData AguaLStatementContract AguaLAbortClass
  AguaLReasonWord AguaLSourceOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrintedArgs.

Definition formatText cls :=
  if cls =? 2 then declineText else if cls =? 1 then rejectText else errorText.
Definition separator index := if index =? 0 then emptyText else colonText.

Definition CallStrings (d : data) l :=
  let argument r := CString (dmem d) (regs d r) in
  match l with
  | Exhausted => argument RDI exhaustText
  | Accept => argument RDI acceptText
  | Plain v => argument RDI okText /\ regs d RSI = v /\ regs d RAX = W 0
  | Failure e =>
      let x := errorCode e in
      argument RDI (formatText (tag x)) /\
      argument RSI (separator (why x)) /\
      regs d RAX = W 0 /\
      exists row, nth_error rows (reason x) = Some row /\
        classTag row = tag x /\
        argument RDX (message row)
  end.

Local Opaque site sign32 W U tag why reason rows.
Local Lemma format_read f b m cls :
  DataFile f -> ImageAt f b m ->
  CString m (site b (formatOf cls)) (formatText cls).
Proof.
  intros File Image. unfold formatOf,formatText.
  destruct (cls =? 2).
  - apply (string_read _ _ _ _ _ Image (fmtDecline f File)); [lia| |reflexivity].
    change (10259 + 14 <= 12400). lia.
  - destruct (cls =? 1).
    + apply (string_read _ _ _ _ _ Image (fmtReject f File)); [lia| |reflexivity].
      change (4051 + 14 <= 12400). lia.
    + apply (string_read _ _ _ _ _ Image (fmtError f File)); [lia| |reflexivity].
      change (4241 + 11 <= 12400). lia.
Qed.

Local Lemma separator_read f b m i :
  DataFile f -> ImageAt f b m ->
  CString m (site b (if i =? 0 then 4286 else 11080)) (separator i).
Proof.
  intros File Image. unfold separator. destruct (i =? 0).
  - apply (string_read _ _ _ _ _ Image (fmtEmpty f File)); [lia| |reflexivity].
    change (4286 + 1 <= 12400). lia.
  - apply (string_read _ _ _ _ _ Image (fmtColon f File)); [lia| |reflexivity].
    change (11080 + 3 <= 12400). lia.
Qed.

Theorem read_arguments f b input pins final branch out l :
  DataFile f -> ImageAt f b (dmem branch) -> ImageAt f b (dmem (machine out)) ->
  Corresponds input pins b final branch out l ->
  CallStrings (machine out) l.
Proof.
  intros File Before After [_ [Evidence [_ Sent]]].
  destruct l as [| |v|e]; cbv beta iota zeta delta [CallStrings].
  - destruct Sent as [_ [Ptr _]]. rewrite Ptr.
    apply (string_read _ _ _ _ _ After (fmtExhaust f File)); [lia| |reflexivity].
    change (11070 + 10 <= 12400). lia.
  - destruct Sent as [_ [Ptr _]]. rewrite Ptr.
    apply (string_read _ _ _ _ _ After (fmtAccept f File)); [lia| |reflexivity].
    change (10639 + 7 <= 12400). lia.
  - destruct Sent as [[_ [Ptr _]] Args]. split; [|exact Args]. rewrite Ptr.
    apply (string_read _ _ _ _ _ After (fmtOK f File)); [lia| |reflexivity].
    change (4713 + 9 <= 12400). lia.
  - cbv beta iota zeta delta [SourceEvidence] in Evidence.
    cbv beta iota zeta delta [CallFor] in Sent.
    destruct Evidence as [_ [_ [[_ [_ [_ [Index _]]]] _]]].
    destruct Sent as [[_ [Ptr _]] [Zero [Sep [raw [Read Addr]]]]].
    destruct (X64OutputData.find _ _ Index) as [row [At Class]].
    split; [rewrite Ptr; exact (format_read _ _ _ _ File After)|].
    split; [rewrite Sep; exact (separator_read _ _ _ _ File After)|].
    split; [exact Zero|]. exists row. split; [exact At|]. split; [exact Class|].
    rewrite Addr. rewrite <- source_shift in Read.
    exact (proj2 (read_reason _ _ _ _ _ _ _ File Before After At Read)).
Qed.

End AguaLPrintedArgs.
Print Assumptions AguaLPrintedArgs.read_arguments.
