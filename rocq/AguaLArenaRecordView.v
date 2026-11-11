(** A finite record view contains exactly the schema's stored words.
    Pointwise field preservation suffices, without function extensionality. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema.
Import X64Words AguaL AguaLArenaSchema.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRecordView.
Definition recordWords schema m t i := List.map (fun f=>field schema m t i (W (Z.of_nat f)))
  (seq 0 (Z.to_nat (U (recordWidth schema)))).
Local Opaque U W.
Theorem record_word_index schema f : In f (seq 0 (Z.to_nat (U (recordWidth schema)))) ->
  U (W (Z.of_nat f))<U (recordWidth schema).
Proof.
  intro F; apply in_seq in F; pose proof (U_range (recordWidth schema)).
  assert (Small:0<=Z.of_nat f<U (recordWidth schema)) by lia.
  rewrite U_W,Z.mod_small by lia; lia.
Qed.
Theorem record_words_frame schema m mf t i :
  (forall f,U f<U (recordWidth schema) -> field schema mf t i f=field schema m t i f) ->
  recordWords schema mf t i=recordWords schema m t i.
Proof.
  intro Fields; unfold recordWords; apply map_ext_in; intros f F; apply Fields,record_word_index; exact F.
Qed.
Print Assumptions record_words_frame.
End AguaLArenaRecordView.
