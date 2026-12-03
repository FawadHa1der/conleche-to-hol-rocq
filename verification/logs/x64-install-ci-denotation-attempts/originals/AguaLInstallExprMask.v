(** Source-only successor to the reset/trace packet. A successful concrete
    expression read already checks the 32-bit handle range. The literal CI
    mask therefore preserves that handle without a supplied range premise. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaLArenaHandle.
From ConLeche Require Import AguaLArenaHandleBitOps.
From ConLeche Require Import AguaLArenaExprPhysical.
From ConLeche Require Import AguaLArenaExprMemoryReadback.
From ConLeche Require Import AguaLArenaFullExprMemory.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
Import X64Words X64CompilerBin AguaLArenaHandle AguaLArenaHandleBitOps
 AguaLArenaExprPhysical AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory
 AguaLFrontDeclRowMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallExprMask.
Local Opaque U W.
Theorem meaning_bound levels m handle value:
 FullExpressionReadback levels m handle value->U handle<hmodulus.
Proof.
 intros[nf[lf[fuel Read]]].
 unfold denoteFullMemoryExpr in Read;destruct fuel as[|fuel];[discriminate|].
 cbn[denoteMemoryExpr]in Read.
 unfold physicalExprView in Read.
 destruct(U handle<?hmodulus)eqn:Range;[apply Z.ltb_lt;exact Range|discriminate].
Qed.
Theorem identity levels m handle value:
 FullExpressionReadback levels m handle value->
 evalBin BAnd handle(W 4294967295)=handle.
Proof.
 intro Meaning;pose proof(meaning_bound levels m handle value Meaning)as Bound.
 change(evalBin BAnd handle(W(Z.ones 32))=handle).
 rewrite word_and_ones by(unfold wordModulus;cbn;lia).
 rewrite Z.mod_small;[apply W_U|].
 pose proof(U_range handle);unfold hmodulus in Bound;change(0<=U handle<4294967296);lia.
Qed.
End AguaLInstallExprMask.
Print Assumptions AguaLInstallExprMask.identity.
