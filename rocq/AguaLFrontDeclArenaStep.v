(** The actual append count identifies the freshly written row, so the
    independently proved live-row result extends the complete arena. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory
 AguaLFrontDeclPushGeometry AguaLFrontDeclRowLifetime AguaLFrontDeclArena.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushGeometry
 AguaLFrontDeclRowLifetime AguaLFrontDeclArena.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclArenaStep.
Local Opaque U W add.
Theorem declaration_arena_step levels m final declarations declaration index:
 DeclarationArena levels m declarations->DeclarationRowsPreserved levels m final->
 U(declarationCount final)=U(declarationCount m)+1->
 U index<1152921504606846976->declarationCount final=add index(W 1)->
 LiveDeclarationRow levels final index declaration->
 DeclarationArena levels final(declarations++[declaration]).
Proof.
 intros Arena Rows Count Small Header New.
 assert(Index:index=declarationCount m).
 { apply U_injective;rewrite Header,decl_count_unsigned in Count by exact Small;lia. }
 subst index;exact(declaration_arena_append levels m final declarations declaration Arena Rows Count New).
Qed.
End AguaLFrontDeclArenaStep.
Print Assumptions AguaLFrontDeclArenaStep.declaration_arena_step.
