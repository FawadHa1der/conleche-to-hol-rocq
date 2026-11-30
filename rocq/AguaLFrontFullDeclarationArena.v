(** A whole physical declaration arena records every declaration in source
    order, including its bounded allocated parameter slice and full readback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaHandleBitOps AguaLFrontFullDeclarationRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandleBitOps AguaLFrontFullDeclarationRow.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationArena.
Definition fullDeclarationCount m:=readWord m(tier0 67)(W 0).
Definition FullDeclarationArena levels m declarations:=
 U(fullDeclarationCount m)=Z.of_nat(List.length declarations)/\
 forall index declaration,nth_error declarations index=Some declaration->
 FullDeclarationRow levels m(W(Z.of_nat index))declaration.
Definition FullDeclarationRowsPreserved levels m final:=forall index declaration,
 U index<U(fullDeclarationCount m)->FullDeclarationRow levels m index declaration->FullDeclarationRow levels final index declaration.
Local Opaque U W.
Theorem full_declaration_arena_empty levels m:fullDeclarationCount m=W 0->FullDeclarationArena levels m[].
Proof. intro Empty;split;[rewrite Empty;reflexivity|intros index declaration Read;destruct index;discriminate]. Qed.
Theorem full_declaration_arena_append levels m final declarations declaration:
 FullDeclarationArena levels m declarations->FullDeclarationRowsPreserved levels m final->
 U(fullDeclarationCount final)=U(fullDeclarationCount m)+1->
 FullDeclarationRow levels final(fullDeclarationCount m)declaration->FullDeclarationArena levels final(declarations++[declaration]).
Proof.
 intros[Count Rows]Old Next New;split.
 - rewrite Next,Count,length_app;cbn[List.length];rewrite Nat2Z.inj_add;reflexivity.
 - intros index value Read;pose proof(U_range(fullDeclarationCount m))as Bound.
   destruct(Nat.lt_ge_cases index(List.length declarations))as[Before|After].
   + rewrite nth_error_app1 in Read by exact Before;apply Old.
     * rewrite word_constant_value,Count by lia;lia.
     * apply Rows;exact Read.
   + rewrite nth_error_app2 in Read by exact After.
     destruct(index-List.length declarations)%nat eqn:Difference;[|destruct n;discriminate].
     cbn[nth_error]in Read;injection Read as Same;subst value.
     assert(Index:index=List.length declarations)by lia;subst index.
     assert(Header:fullDeclarationCount m=W(Z.of_nat(List.length declarations)))by(rewrite <-Count;apply eq_sym,W_U).
     rewrite <-Header;exact New.
Qed.
End AguaLFrontFullDeclarationArena.
Print Assumptions AguaLFrontFullDeclarationArena.full_declaration_arena_append.
