(** Exact checker names read directly from the physical record/pool heap,
    with the logical correspondence proved from the full name-store relation. *)
From ConLeche Require Import Syntax AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaNameSyntax AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameMemoryReadback AguaLArenaNameMemoryExtension.
Import AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStores
  AguaLArenaNameGraphExtension AguaLArenaNameMemoryReadback AguaLArenaNameMemoryExtension.
Unset Implicit Arguments.
Module AguaLArenaNameMemorySyntax.
Definition denoteMemorySyntaxName m fuel h := option_map nameToSyntax (denoteMemoryName m fuel h).
Theorem name_memory_syntax_readback graph m fuel h : NameStores graph m ->
  denoteMemorySyntaxName m fuel h=denoteSyntaxName graph fuel h.
Proof.
  intros [Obs _]; unfold denoteMemorySyntaxName,denoteSyntaxName; rewrite (name_memory_readback graph m Obs); reflexivity.
Qed.
Theorem name_memory_syntax_sound graph m fuel h n : NameStores graph m ->
  denoteMemorySyntaxName m fuel h=Some n -> NameDenotes graph h (syntaxToName n).
Proof. intro All; rewrite (name_memory_syntax_readback graph m fuel h All); apply syntax_name_sound. Qed.
Theorem name_memory_syntax_complete graph m h n fuel : NameStores graph m ->
  NameDenotes graph h (syntaxToName n) -> (nameDepth (syntaxToName n)<=fuel)%nat ->
  denoteMemorySyntaxName m fuel h=Some n.
Proof. intro All; rewrite (name_memory_syntax_readback graph m fuel h All); apply syntax_name_complete. Qed.
Theorem name_memory_syntax_extend before after m mf fuel h n : NameStores before m -> NameStores after mf ->
  NameViewsExtend before after -> denoteMemorySyntaxName m fuel h=Some n -> denoteMemorySyntaxName mf fuel h=Some n.
Proof.
  intros Before After Views; rewrite (name_memory_syntax_readback before m fuel h Before),
    (name_memory_syntax_readback after mf fuel h After); apply syntax_name_extend; exact Views.
Qed.
Print Assumptions name_memory_syntax_readback.
Print Assumptions name_memory_syntax_extend.
End AguaLArenaNameMemorySyntax.
