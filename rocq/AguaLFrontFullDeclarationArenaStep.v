(** The actual append count identifies the freshly written row, so the
    independently proved live-row result extends the complete arena. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory
 AguaLFrontDeclPushGeometry AguaLFrontDeclRowLifetime AguaLFrontFullDeclarationArena.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushGeometry
 AguaLFrontDeclRowLifetime AguaLFrontFullDeclarationArena.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationArenaStep.
Local Opaque U W add.
Theorem full_declaration_arena_step levels m final declarations declaration index:
 FullDeclarationArena levels m declarations->FullDeclarationRowsPreserved levels m final->
 U(fullDeclarationCount final)=U(fullDeclarationCount m)+1->
 U index<1152921504606846976->fullDeclarationCount final=add index(W 1)->
 LiveDeclarationRow levels final index declaration->
 FullDeclarationArena levels final(declarations++[declaration]).
Proof.
 intros Arena Rows Count Small Header New.
 assert(Index:index=fullDeclarationCount m).
 { apply U_injective;rewrite Header,decl_count_unsigned in Count by exact Small;lia. }
 subst index;exact(full_declaration_arena_append levels m final declarations declaration Arena Rows Count(or_introl New)).
Qed.
End AguaLFrontFullDeclarationArenaStep.
Print Assumptions AguaLFrontFullDeclarationArenaStep.full_declaration_arena_step.
