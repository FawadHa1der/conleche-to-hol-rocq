(** The declaration-only state extension keeps every physical source ID
    and shared arena invariant while recording the exact appended syntax. *)
From ConLeche Require Import Frontend AguaLFrontTenSourceState AguaLFrontDeclSourceState
 AguaLFrontDeclMemoryFrame AguaLFrontDeclUtf8Append.
Import AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontDeclMemoryFrame AguaLFrontDeclUtf8Append.
Unset Implicit Arguments.
Module AguaLFrontDeclAppendState.
Theorem ten_source_declaration_append names levels lists graph persistent scratch m handles nameHandles levelHandles raw declaration:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles(appendDeclaration raw declaration).
Proof.
 intro State;eapply decl_source_state with(m:=m)(st:=raw);try exact State;try reflexivity.
 constructor;intros;reflexivity.
Qed.
End AguaLFrontDeclAppendState.
Print Assumptions AguaLFrontDeclAppendState.ten_source_declaration_append.
