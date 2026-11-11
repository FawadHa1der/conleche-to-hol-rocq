(** Fields outside the exact record-writing interval are unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaWriteRecord.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaWriteRecord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWriteRecordFrame.
Local Opaque U W add mul.
Theorem write_record_field_frame s t c i f vs m first : SchemaWF s ->
  U c<1073741824 -> U i<1073741824 -> U f<U (recordWidth s) ->
  U first+Z.of_nat (List.length vs)<=U (recordWidth s) ->
  (i<>c \/ U f<U first \/ U first+Z.of_nat (List.length vs)<=U f) ->
  field s (writeRecord s t c m first vs) t i f=field s m t i f.
Proof.
  revert m first; induction vs as [|v vs IH]; intros m first WF C I F Fit Outside; [reflexivity|].
  assert (NextFit:U (add first (W 1))=U first+1 /\
      U (add first (W 1))+Z.of_nat (List.length vs)<=U (recordWidth s)).
  { apply field_next; [exact WF|exact Fit]. }
  destruct NextFit as [Next Tail].
  cbn [List.length] in Fit,Outside; rewrite Nat2Z.inj_succ in Fit,Outside.
  cbn [writeRecord]; rewrite IH by (try assumption; rewrite Next; intuition lia).
  unfold field; apply read_word_set64_index; intro Same.
  assert (First:U first<U (recordWidth s)) by lia.
  destruct (address_injective s c first i f WF C First I F Same) as [CI FF].
  subst i f; destruct Outside as [Different|[Before|After]]; try contradiction; lia.
Qed.
Print Assumptions write_record_field_frame.
End AguaLArenaWriteRecordFrame.
