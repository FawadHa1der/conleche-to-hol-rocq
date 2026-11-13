(** Exact Syntax levels interpreted through the finite arena graph and the
    physical name record/pool decoder. The shared stores witness the graph. *)
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaNameLevelSyntax
  AguaLArenaLevelSyntax AguaLFrontIdFrame.
Import X64Words AguaL AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameStores
  AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaNameLevelSyntax AguaLArenaLevelSyntax AguaLFrontIdFrame.
Unset Implicit Arguments.
Module AguaLFrontLevelMeaning.
Definition FrontLevelMeaning levels m h (level:Syntax.Level) :=
  exists namesFuel levelFuel,
    denoteSyntaxLevel (denoteMemorySyntaxName m namesFuel) levels levelFuel h=Some level.
Theorem front_level_meaning_names names names' levels before after h level :
  NameStores names before -> NameStores names' after -> NameViewsExtend names names' ->
  FrontLevelMeaning levels before h level -> FrontLevelMeaning levels after h level.
Proof.
  intros Before After Views [namesFuel [levelFuel Read]];exists namesFuel,levelFuel.
  exact (name_level_syntax_preserved names names' before after levels namesFuel levelFuel h level Before After Views Read).
Qed.
Theorem front_level_meaning_frame names levels before after :
  NameLevelState names levels before -> FrontIdFrame before after ->
  forall h level,FrontLevelMeaning levels before h level -> FrontLevelMeaning levels after h level.
Proof.
  intros State Frame h level Read.
  pose proof (front_id_shared_state names levels before after Frame State) as Final.
  exact (front_level_meaning_names names names levels before after h level
    (state_names _ _ _ State) (state_names _ _ _ Final) (fun h node Read=>Read) Read).
Qed.
Print Assumptions front_level_meaning_frame.
End AguaLFrontLevelMeaning.
