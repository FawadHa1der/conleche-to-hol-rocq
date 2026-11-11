(** A checked in-bounds record append writes precisely each supplied word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaWriteRecord AguaLArenaWriteRecordFrame.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaSchema
  AguaLArenaWriteRecord AguaLArenaWriteRecordFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWriteRecordValue.
Local Opaque U W add mul.
Lemma read_word_here m a i v : bound i (words m a)=true ->
  readWord (set64 m a i v) a i=v.
Proof.
  intro Inside; rewrite read_word_set64,X64Words.eqb_refl,Inside.
  unfold tierEq; rewrite Nat.eqb_refl,Bool.eqb_reflx; reflexivity.
Qed.
Theorem write_record_field_value s t c f vs m first : SchemaWF s ->
  U c<1073741824 -> U f<U (recordWidth s) ->
  U first+Z.of_nat (List.length vs)<=U (recordWidth s) ->
  U first<=U f<U first+Z.of_nat (List.length vs) ->
  bound (address s c f) (words m (tierA (recordArray s) t))=true ->
  field s (writeRecord s t c m first vs) t c f=
    getD (W 0) vs (U f-U first).
Proof.
  revert m first; induction vs as [|v vs IH]; intros m first WF C F Fit Span Inside.
  - cbn [List.length] in Span; lia.
  - destruct (field_next s first vs WF Fit) as [Next Tail].
    cbn [List.length] in Fit,Span; rewrite Nat2Z.inj_succ in Fit,Span.
    cbn [writeRecord]; destruct (Z.eq_dec (U f) (U first)) as [Eq|Different].
    + assert (Same:f=first) by (apply U_injective; exact Eq); subst f.
      rewrite write_record_field_frame by (try assumption; right; left; lia).
      unfold field; rewrite read_word_here by exact Inside.
      rewrite Z.sub_diag; reflexivity.
    + rewrite IH; try assumption.
      * unfold getD; cbn [getZ]; rewrite (proj2 (Z.eqb_neq (U f-U first) 0) ltac:(lia)).
        rewrite (proj2 (Z.ltb_lt 0 (U f-U first)) ltac:(lia)),Next.
        replace (U f-(U first+1)) with (U f-U first-1) by lia; reflexivity.
      * rewrite Next; lia.
      * unfold bound in *; rewrite size_set64; exact Inside.
Qed.
Print Assumptions write_record_field_value.
End AguaLArenaWriteRecordValue.
