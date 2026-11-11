(** Exact pinned StoreLib.wrRec, including its array and size frames. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWriteRecord.
Fixpoint writeRecord s t c m f (vs:list word) := match vs with
  | []=>m
  | v::rest=>writeRecord s t c (set64 m (tierA (recordArray s) t) (address s c f) v)
      (add f (W 1)) rest
  end.
Local Opaque U W.
Lemma words_set64_other m a b i v : b<>a -> words (set64 m a i v) b=words m b.
Proof.
  intro Other; cbn [set64 words]; destruct (tierEq b a) eqn:Eq;
    [apply tierEq_eq in Eq; contradiction|reflexivity].
Qed.
Theorem write_record_other s t c b vs m f : b<>tierA (recordArray s) t ->
  words (writeRecord s t c m f vs) b=words m b.
Proof.
  revert m f; induction vs as [|v vs IH]; intros m f Other; [reflexivity|].
  cbn [writeRecord]; rewrite IH by exact Other; apply words_set64_other; exact Other.
Qed.
Theorem write_record_size s t c b vs m f :
  List.length (words (writeRecord s t c m f vs) b)=List.length (words m b).
Proof.
  revert m f; induction vs as [|v vs IH]; intros m f; [reflexivity|].
  cbn [writeRecord]; rewrite IH; apply size_set64.
Qed.
Theorem write_record_bytes s t c b vs m f :
  bytes (writeRecord s t c m f vs) b=bytes m b.
Proof.
  revert m f; induction vs as [|v vs IH]; intros m f; [reflexivity|].
  cbn [writeRecord]; rewrite IH; reflexivity.
Qed.
Theorem write_record_globals s t c g vs m f :
  globals (writeRecord s t c m f vs) g=globals m g.
Proof.
  revert m f; induction vs as [|v vs IH]; intros m f; [reflexivity|].
  cbn [writeRecord]; rewrite IH; reflexivity.
Qed.
Lemma field_next s f (vs:list word) : SchemaWF s ->
  U f+Z.of_nat (List.length (W 0::vs))<=U (recordWidth s) ->
  U (add f (W 1))=U f+1 /\
  U (add f (W 1))+Z.of_nat (List.length vs)<=U (recordWidth s).
Proof.
  intros WF Fit; cbn [List.length] in Fit; rewrite Nat2Z.inj_succ in Fit.
  pose proof (width_bound s WF) as Width; pose proof (U_range f).
  assert (Next:U (add f (W 1))=U f+1).
  { rewrite add_unsigned,one_unsigned,Z.mod_small; [reflexivity|unfold wordModulus; lia]. }
  rewrite Next; split; lia.
Qed.
Print Assumptions write_record_size.
End AguaLArenaWriteRecord.
