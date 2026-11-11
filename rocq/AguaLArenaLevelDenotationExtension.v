(** The recursive interpretation follows finite-table extension. The name
    decoder may itself grow while preserving its successful old readings. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaLevelGraph AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelGraphExtension.
Import X64Words AguaLArenaLevelGraph AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelGraphExtension.
Unset Implicit Arguments.
Module AguaLArenaLevelDenotationExtension.
Definition NameDecoderExtend N (before after:word->option N) := forall h n,before h=Some n -> after h=Some n.
Theorem level_denotes_extend N names names' before after h a :
  NameDecoderExtend N names names' -> LevelViewsExtend before after ->
  LevelDenotes N names before h a -> LevelDenotes N names' after h a.
Proof.
  intros Names Views D; induction D.
  - eapply denotes_zero; exact (Views _ _ _ H).
  - eapply denotes_succ; [exact (Views _ _ _ H)|exact IHD].
  - eapply denotes_max; [exact (Views _ _ _ H)|exact IHD1|exact IHD2].
  - eapply denotes_imax; [exact (Views _ _ _ H)|exact IHD1|exact IHD2].
  - eapply denotes_param; [exact (Views _ _ _ H)|exact (Names _ _ H0)].
Qed.
Theorem evaluated_level_extend N names names' before after fuel h a :
  NameDecoderExtend N names names' -> LevelGraphExtend before after ->
  denoteLevel N names before fuel h=Some a ->
  exists fuel',denoteLevel N names' after fuel' h=Some a.
Proof.
  intros Names Ext E; apply level_denotes_iff.
  apply (level_denotes_extend N names names' before after h a Names).
  - now apply level_graph_views_extend.
  - eapply denote_level_sound; exact E.
Qed.
Print Assumptions level_denotes_extend.
End AguaLArenaLevelDenotationExtension.
