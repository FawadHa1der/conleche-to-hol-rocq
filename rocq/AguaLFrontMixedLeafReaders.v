(** Existing concrete expression leaf meanings survive interleaved name and
    level construction, using the actual graph extensions and physical stores. *)
From ConLeche Require Import Syntax X64Words AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax
 AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Import X64Words AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax
 AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Unset Implicit Arguments.
Module AguaLFrontMixedLeafReaders.
Theorem level_readers_views_extend N read read' before after:
 (forall h value,read h=Some value->read' h=Some value)->LevelViewsExtend before after->
 forall fuel h tree,denoteLevel N read before fuel h=Some tree->denoteLevel N read' after fuel h=Some tree.
Proof.
 intros Readers Views fuel;induction fuel as[|fuel IH];intros h tree Run;[discriminate|].
 cbn[denoteLevel]in *;destruct(levelView before h)as[[node d]|]eqn:View;[|discriminate].
 rewrite(Views _ _ _ View);destruct node as[|u|u v|u v|n];try exact Run.
 - destruct(denoteLevel N read before fuel u)as[a|]eqn:A;[|discriminate];rewrite(IH u a A);exact Run.
 - destruct(denoteLevel N read before fuel u)as[a|]eqn:A;[|discriminate].
   destruct(denoteLevel N read before fuel v)as[b|]eqn:B;[|discriminate];rewrite(IH u a A),(IH v b B);exact Run.
 - destruct(denoteLevel N read before fuel u)as[a|]eqn:A;[|discriminate].
   destruct(denoteLevel N read before fuel v)as[b|]eqn:B;[|discriminate];rewrite(IH u a A),(IH v b B);exact Run.
 - destruct(read n)as[value|]eqn:Name;[|discriminate];rewrite(Readers n value Name);exact Run.
Qed.
Theorem mixed_memory_level_readers names names' levels levels' m final nf lf:
 NameStores names m->NameStores names' final->NameViewsExtend names names'->LevelViewsExtend levels levels'->forall h value,
 denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf h=Some value->
 denoteSyntaxLevel(denoteMemorySyntaxName final nf)levels' lf h=Some value.
Proof.
 intros Before After Names Levels h value;unfold denoteSyntaxLevel.
 destruct(denoteLevel Syntax.Name(denoteMemorySyntaxName m nf)levels lf h)as[tree|]eqn:Read;[|discriminate].
 rewrite(level_readers_views_extend Syntax.Name _ _ levels levels'
 (fun h value=>name_memory_syntax_extend names names' m final nf h value Before After Names)Levels lf h tree Read);auto.
Qed.
Theorem mixed_memory_list_readers names names' levels levels' lists lists' m final nf lf:
 NameStores names m->NameStores names' final->NameViewsExtend names names'->LevelViewsExtend levels levels'->
 UniverseListsObserved lists m->UniverseListsObserved lists' final->UniverseListViewsExtend lists lists'->forall h values,
 denoteMemoryUniverseList levels m nf lf h=Some values->denoteMemoryUniverseList levels' final nf lf h=Some values.
Proof.
 intros Before After Names Levels Obs Obs' Lists h values.
 rewrite(universe_list_syntax_readback lists levels m nf lf h Obs),(universe_list_syntax_readback lists' levels' final nf lf h Obs').
 apply universe_list_syntax_extend;[exact Lists|exact(mixed_memory_level_readers names names' levels levels' m final nf lf Before After Names Levels)].
Qed.
End AguaLFrontMixedLeafReaders.
Print Assumptions AguaLFrontMixedLeafReaders.mixed_memory_list_readers.
