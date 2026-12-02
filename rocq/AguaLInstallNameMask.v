(** The installation dispatcher's 32-bit name mask preserves a physically
    represented source name handle; boundedness follows from the actual graph. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaLArenaHandle
 AguaLArenaHandleBitOps AguaLArenaNameGraphView AguaLArenaNameStores
 AguaLArenaNameDenotation AguaLArenaNameMemorySyntax AguaLFrontNameMeaning.
Import X64Words X64CompilerBin AguaLArenaHandle AguaLArenaHandleBitOps
 AguaLArenaNameGraphView AguaLArenaNameStores AguaLArenaNameDenotation
 AguaLArenaNameMemorySyntax AguaLFrontNameMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallNameMask.
Theorem meaning_bound graph m handle name:
 NameStores graph m->FrontNameMeaning m handle name->U handle<hmodulus.
Proof.
 intros Stores[fuel Meaning].
 pose proof(name_memory_syntax_sound graph m fuel handle name Stores Meaning)as Denotes.
 destruct Denotes;eapply name_view_fit;eassumption.
Qed.
Theorem identity graph m handle name:
 NameStores graph m->FrontNameMeaning m handle name->
 evalBin BAnd handle(W 4294967295)=handle.
Proof.
 intros Stores Meaning;pose proof(meaning_bound graph m handle name Stores Meaning)as Bound.
 change(evalBin BAnd handle(W(Z.ones 32))=handle).
 rewrite word_and_ones by(unfold wordModulus;cbn;lia).
 rewrite Z.mod_small;[apply W_U|].
 pose proof(U_range handle);unfold hmodulus in Bound;change(0<=U handle<4294967296);lia.
Qed.
End AguaLInstallNameMask.
Print Assumptions AguaLInstallNameMask.identity.
