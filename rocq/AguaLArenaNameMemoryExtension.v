(** Successful recursive heap-name readings survive the proved physical
    store extension; larger fuel does not change an existing result. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaNameGraphExtension AguaLArenaNameEvaluationExtension AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameGraphExtension
  AguaLArenaNameEvaluationExtension AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaNameMemoryExtension.
Theorem name_memory_extend before after m mf fuel h n : NameStores before m -> NameStores after mf ->
  NameViewsExtend before after -> denoteMemoryName m fuel h=Some n -> denoteMemoryName mf fuel h=Some n.
Proof.
  intros [Before _] [After _] Views.
  rewrite (name_memory_readback before m Before),(name_memory_readback after mf After).
  apply denote_name_extend; exact Views.
Qed.
Theorem name_memory_mono graph m fuel later h n : NameStores graph m -> (fuel<=later)%nat ->
  denoteMemoryName m fuel h=Some n -> denoteMemoryName m later h=Some n.
Proof.
  intros [Obs _] Bound; rewrite !(name_memory_readback graph m Obs).
  apply denote_name_mono; exact Bound.
Qed.
Theorem name_memory_denotes graph m h n : NameStores graph m ->
  (NameDenotes graph h n <-> exists fuel,denoteMemoryName m fuel h=Some n).
Proof.
  intros [Obs _]; rewrite name_denotes_iff; split; intros [fuel Eval]; exists fuel;
    rewrite (name_memory_readback graph m Obs) in *; exact Eval.
Qed.
Print Assumptions name_memory_extend.
Print Assumptions name_memory_denotes.
End AguaLArenaNameMemoryExtension.
