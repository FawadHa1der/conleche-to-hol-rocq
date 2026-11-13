(** Level parameter decoding is instantiated by recursive reads of the
    physical name heap. The graph-based version is proved equivalent. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaNameGraphExtension AguaLArenaNameEvaluationExtension AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaNameMemoryExtension AguaLArenaLevelGraph
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelDenotationExtension.
Import AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameGraphExtension
  AguaLArenaNameEvaluationExtension AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaNameMemoryExtension
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelDenotationExtension.
Unset Implicit Arguments.
Module AguaLArenaLevelNames.
Definition denoteNamedLevel names namesFuel levels fuel h :=
  denoteLevel nameTree (denoteName names namesFuel) levels fuel h.
Definition denoteHeapNamedLevel m namesFuel levels fuel h :=
  denoteLevel nameTree (denoteMemoryName m namesFuel) levels fuel h.
Theorem name_decoder_congruence N before after levels : (forall h,before h=after h) -> forall fuel h,
  denoteLevel N before levels fuel h=denoteLevel N after levels fuel h.
Proof.
  intros Agree fuel; induction fuel as [|fuel IH]; intro h; [reflexivity|].
  cbn [denoteLevel]; destruct (levelView levels h) as [[node d]|]; [|reflexivity].
  destruct node; try reflexivity; try (rewrite !IH; reflexivity).
  rewrite Agree; reflexivity.
Qed.
Theorem heap_named_level_readback names m namesFuel levels fuel h : NameStores names m ->
  denoteHeapNamedLevel m namesFuel levels fuel h=denoteNamedLevel names namesFuel levels fuel h.
Proof.
  intros [Obs _]; apply name_decoder_congruence; intro key; apply name_memory_readback; exact Obs.
Qed.
Theorem heap_name_decoder_extend names names' m mf fuel later : NameStores names m -> NameStores names' mf ->
  NameViewsExtend names names' -> (fuel<=later)%nat ->
  NameDecoderExtend nameTree (denoteMemoryName m fuel) (denoteMemoryName mf later).
Proof.
  intros Before After Views Bound key n Eval.
  apply (name_memory_mono names' mf fuel later key n After Bound).
  exact (name_memory_extend names names' m mf fuel key n Before After Views Eval).
Qed.
Theorem heap_named_level_extend names names' m mf namesFuel later levels levels' h tree :
  NameStores names m -> NameStores names' mf -> NameViewsExtend names names' -> (namesFuel<=later)%nat ->
  LevelViewsExtend levels levels' ->
  LevelDenotes nameTree (denoteMemoryName m namesFuel) levels h tree ->
  LevelDenotes nameTree (denoteMemoryName mf later) levels' h tree.
Proof.
  intros Before After Names Bound Levels D; eapply level_denotes_extend;
    [apply heap_name_decoder_extend with (names:=names) (names':=names'); eassumption|exact Levels|exact D].
Qed.
Print Assumptions heap_named_level_readback.
Print Assumptions heap_named_level_extend.
End AguaLArenaLevelNames.
