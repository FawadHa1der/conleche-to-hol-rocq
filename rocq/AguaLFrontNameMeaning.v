(** Concrete physical heap decoding of name handles used by the frontend.
    The finite readback is the previously defined record-and-pool decoder. *)
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLFrontIdFrame.
Import X64Words AguaL AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameStores
  AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLFrontIdFrame.
Unset Implicit Arguments.
Module AguaLFrontNameMeaning.
Definition FrontNameMeaning m h (name:Syntax.Name) :=
  exists fuel,denoteMemorySyntaxName m fuel h=Some name.
Theorem front_name_meaning_extend names names' before after h name :
  NameStores names before -> NameStores names' after -> NameViewsExtend names names' ->
  FrontNameMeaning before h name -> FrontNameMeaning after h name.
Proof.
  intros Before After Extend [fuel Decoded];exists fuel.
  exact (name_memory_syntax_extend names names' before after fuel h name Before After Extend Decoded).
Qed.
Theorem front_name_meaning_frame names levels before after :
  NameLevelState names levels before -> FrontIdFrame before after ->
  forall h name,FrontNameMeaning before h name -> FrontNameMeaning after h name.
Proof.
  intros State Frame h name [fuel Decoded].
  pose proof (front_id_shared_state names levels before after Frame State) as Final.
  exists fuel;rewrite (name_memory_syntax_readback names after fuel h (state_names _ _ _ Final)).
  rewrite (name_memory_syntax_readback names before fuel h (state_names _ _ _ State)) in Decoded.
  exact Decoded.
Qed.
Print Assumptions front_name_meaning_frame.
End AguaLFrontNameMeaning.
