(** Exact frontend level decoding follows proved physical graph extension;
    neither the name decoder nor the level arena is supplied as an oracle. *)
From ConLeche Require Import Syntax X64Words AguaLArenaNameGraphExtension AguaLArenaNameStores
  AguaLArenaNameMemorySyntax AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelDenotationExtension AguaLArenaLevelSyntax AguaLFrontLevelMeaning.
Import X64Words AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaNameMemorySyntax
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelDenotationExtension AguaLArenaLevelSyntax AguaLFrontLevelMeaning.
Unset Implicit Arguments.
Module AguaLFrontLevelExtension.
Theorem front_level_meaning_extend names names' levels levels' before after h level :
  NameStores names before -> NameStores names' after -> NameViewsExtend names names' ->
  LevelViewsExtend levels levels' ->
  FrontLevelMeaning levels before h level -> FrontLevelMeaning levels' after h level.
Proof.
  intros Names Names' NameViews LevelViews [namesFuel [levelFuel Read]].
  unfold denoteSyntaxLevel in Read.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName before namesFuel) levels levelFuel h)
    as [tree|] eqn:Tree;[|discriminate].
  assert (Denotes:LevelDenotes Syntax.Name (denoteMemorySyntaxName after namesFuel) levels' h tree).
  { eapply level_denotes_extend;[|exact LevelViews|eapply denote_level_sound;exact Tree].
    intros key name Decoded;exact (name_memory_syntax_extend names names' before after namesFuel key name Names Names' NameViews Decoded). }
  destruct (proj1 (level_denotes_iff Syntax.Name (denoteMemorySyntaxName after namesFuel) levels' h tree) Denotes)
    as [fuel Eval].
  exists namesFuel,fuel;unfold denoteSyntaxLevel;rewrite Eval;exact Read.
Qed.
Print Assumptions front_level_meaning_extend.
End AguaLFrontLevelExtension.
