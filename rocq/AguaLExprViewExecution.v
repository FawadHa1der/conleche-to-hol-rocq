(** The original e_view function returns four words and preserves the full
    caller state; forall/sort payloads are exact physical record reads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaLevelColumnCode AguaLFirstCallAccepted AguaLExprViewCode AguaLExprViewHead AguaLExprViewCases.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaLevelColumnCode AguaLFirstCallAccepted AguaLExprViewCode AguaLExprViewHead AguaLExprViewCases.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLExprViewExecution.
Local Opaque U W exec invoke.
Theorem expr_view p fuel table s h returned final:
 lookup p "e_view"=Some(exactExprView table)->
 invoke p(exec p fuel)"e_view"[h]s=Ok(returned,final)->
 final=s/\exists a b c,returned=[handleTagWord table h;a;b;c]/\
 (handleTagWord table h=W 6->a=keyLow(readWord(heap s)(tierA 29(handleTierWord h))(handleIndexWord h))/\
                           b=keyHigh(readWord(heap s)(tierA 29(handleTierWord h))(handleIndexWord h)))/\
 (handleTagWord table h=W 2->a=readWord(heap s)(tierA 16(handleTierWord h))(handleIndexWord h)).
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactExprView table)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)(exprViewHead table exprViewCases)(State(heap s)(localsInit[h]))=Ok(signal,last))in Body.
 pose proof(expr_view_head _ _ _ _ _ _ _ Body)as Cases.
 destruct(expr_view_cases _ _ _ _ _ Cases)as[Heap[a[b[c[Signal[Forall Sort]]]]]].
 cbn[exprViewState setLoc heap locals localsInit nth Nat.eqb]in Heap,Signal,Forall,Sort.
 subst final;rewrite Heap;split;[destruct s;reflexivity|].
 exists a,b,c;split;[rewrite Signal in Returned;exact Returned|auto].
Qed.
End AguaLExprViewExecution.
Print Assumptions AguaLExprViewExecution.expr_view.
