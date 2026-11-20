(** Successful finite level/name readings survive additional fuel. The name
    reader may move to an unchanged concrete name arena at the same time. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelSyntax
 AguaLArenaNamedLevelExtension AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaNameSyntax AguaLArenaNameMemorySyntax.
Import X64Words AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelSyntax
 AguaLArenaNamedLevelExtension AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaNameSyntax AguaLArenaNameMemorySyntax.
Unset Implicit Arguments.
Module AguaLArenaLevelFuelExtension.
Theorem denote_level_mono N names graph fuel:forall later h tree,(fuel<=later)%nat->
 denoteLevel N names graph fuel h=Some tree->denoteLevel N names graph later h=Some tree.
Proof.
 induction fuel as[|fuel IH];intros later h tree Bound Read;[discriminate|].
 destruct later as[|later];[lia|];cbn[denoteLevel]in *;destruct(levelView graph h)as[[node d]|];[|discriminate].
 destruct node as[|u|u v|u v|n];try exact Read.
 - destruct(denoteLevel N names graph fuel u)as[a|]eqn:A;[|discriminate];rewrite(IH later u a ltac:(lia)A);exact Read.
 - destruct(denoteLevel N names graph fuel u)as[a|]eqn:A;[|discriminate];destruct(denoteLevel N names graph fuel v)as[b|]eqn:B;[|discriminate].
   rewrite(IH later u a ltac:(lia)A),(IH later v b ltac:(lia)B);exact Read.
 - destruct(denoteLevel N names graph fuel u)as[a|]eqn:A;[|discriminate];destruct(denoteLevel N names graph fuel v)as[b|]eqn:B;[|discriminate].
   rewrite(IH later u a ltac:(lia)A),(IH later v b ltac:(lia)B);exact Read.
Qed.
Theorem memory_name_fuel_frame names m mf fuel later:
 NameStores names m->NameStores names mf->(fuel<=later)%nat->forall h value,
 denoteMemorySyntaxName m fuel h=Some value->denoteMemorySyntaxName mf later h=Some value.
Proof.
 intros Before After Bound h value Read.
 rewrite(name_memory_syntax_readback names mf later h After).
 apply syntax_name_mono with(fuel:=fuel);[exact Bound|].
 rewrite <- (name_memory_syntax_readback names m fuel h Before);exact Read.
Qed.
Theorem syntax_level_readers_fuel names names' graph fuel later:
 (forall h value,names h=Some value->names' h=Some value)->(fuel<=later)%nat->forall h value,
 denoteSyntaxLevel names graph fuel h=Some value->denoteSyntaxLevel names' graph later h=Some value.
Proof.
 intros Names Bound h value;unfold denoteSyntaxLevel.
 destruct(denoteLevel Syntax.Name names graph fuel h)as[tree|]eqn:Read;[|discriminate].
 rewrite(denote_level_mono Syntax.Name names' graph fuel later h tree Bound
 (named_level_evaluation_extend Syntax.Name names names' graph Names fuel h tree Read));auto.
Qed.
Theorem memory_level_fuel_frame names levels m mf nameFuel levelFuel nextNameFuel nextLevelFuel:
 NameStores names m->NameStores names mf->(nameFuel<=nextNameFuel)%nat->(levelFuel<=nextLevelFuel)%nat->forall h value,
 denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel h=Some value->
 denoteSyntaxLevel(denoteMemorySyntaxName mf nextNameFuel)levels nextLevelFuel h=Some value.
Proof.
 intros Before After Names Levels;apply syntax_level_readers_fuel;[exact(memory_name_fuel_frame names m mf nameFuel nextNameFuel Before After Names)|exact Levels].
Qed.
End AguaLArenaLevelFuelExtension.
Print Assumptions AguaLArenaLevelFuelExtension.memory_level_fuel_frame.
