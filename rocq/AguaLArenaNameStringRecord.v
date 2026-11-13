(** String cons records carry the observed prefix/component and their proved
    FNV fingerprint. This property is preserved by concrete writes later. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSchema AguaLArenaSchemas AguaLArenaNamePhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaPoolEqualityBytes AguaLArenaNameStringMatch.
Import ListNotations X64Words AguaLArenaSchema AguaLArenaSchemas AguaLArenaNamePhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaPoolEqualityBytes AguaLArenaNameStringMatch.
Unset Implicit Arguments.
Module AguaLArenaNameStringRecord.
Definition NameStringConsRecord m t i (key:word*list nat) := NameStringRecord m t i key /\
  field (constructorSchema CStr) m t i (W 3)=nameStringHash (fst key) (snd key).
Local Opaque U W.
Theorem name_string_record_match m t i pre o l key : NameStringConsRecord m t i key ->
  (nameStringMatchValue m t i pre o l (nameStringHash pre (namePoolBytes m o l))=true <->
    key=(pre,namePoolBytes m o l)).
Proof.
  destruct key as [parent component]; intros [[Prefix Bytes] Hash]; cbn [fst snd] in Prefix,Bytes,Hash.
  unfold nameStringMatchValue; rewrite !andb_true_iff,!eqb_spec; split.
  - intros [[[P H] L] Equal]; apply pool_eq_bytes in Equal.
    rewrite L in Bytes; rewrite Bytes in Equal; rewrite Prefix in P; f_equal; assumption.
  - intro Key; injection Key as P C; rewrite P in Prefix,Hash; rewrite C in Bytes,Hash.
    assert (Length:field (constructorSchema CStr) m t i (W 2)=l).
    { apply U_injective; pose proof (f_equal (@List.length nat) Bytes) as Size.
      rewrite !name_pool_bytes_length in Size.
      pose proof (U_range (field (constructorSchema CStr) m t i (W 2)));pose proof (U_range l);lia. }
    split; [split; [split; assumption|exact Length]|].
    apply pool_eq_bytes; rewrite Length in Bytes; exact Bytes.
Qed.
Print Assumptions name_string_record_match.
End AguaLArenaNameStringRecord.
