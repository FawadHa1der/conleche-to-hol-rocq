(** The original multi-result assignment passes the exact eight semantic
    declaration slots, including absent-list defaults, to apply_decl. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLRestoreStep AguaLFrontApplyDLineCode
 AguaLFrontDeclCoreFields AguaLFrontDeclRoutingPayload.
Import ListNotations X64Words AguaL AguaLRestoreStep AguaLFrontApplyDLineCode AguaLFrontDeclCoreFields AguaLFrontDeclRoutingPayload.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyDLineSlots.
Definition dlineSlots s values:=assignLocals(locals s)[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values.
Lemma dline_slots_one s values:dlineSlots s values 1%nat=hd(W 0)values.
Proof. reflexivity. Qed.
Lemma dline_slots_args s values:
 evalArgs[Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8](State(heap s)(dlineSlots s values))=
 Ok(declarationRoutedPayload(hd(W 0)values)values).
Proof. destruct values as[|a[|b[|c[|d[|e[|f[|g[|h rest]]]]]]]];reflexivity. Qed.
Theorem dline_ordinary_tail p k s ls values kind:
 hd(W 0)values=ordinaryTag kind->
 restoreStep p k applyDLineTail s(assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)=
 (r<-invoke p k "apply_decl"(declarationRoutedPayload(ordinaryTag kind)values)s;;let '(_,final):=r in Ok([W 0],final)).
Proof.
 intro Tag;unfold applyDLineTail.
 rewrite(restore_guard p k(Compare Eq(Var 1)(Const(W 0)))(W 0)applyDLineKind s
 (assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)false).
 2:{ cbn[evalC evalCmp evalE bind locals assignLocals Nat.eqb];rewrite Tag;destruct kind;reflexivity. }
 cbn beta iota zeta;unfold applyDLineKind.
 rewrite(restore_ite_sequence p k(Compare Eq(Var 1)(Const(W 25)))
 (Seq(Call[9%nat]"apply_ind"[Var 2])(Return[Const(W 0)]))Skip applyDLineFinish s
 (assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)false).
 2:{ cbn[evalC evalCmp evalE bind locals assignLocals Nat.eqb];rewrite Tag;destruct kind;reflexivity. }
 change(restoreStep p k applyDLineFinish s(assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)=
 (r<-invoke p k "apply_decl"(declarationRoutedPayload(ordinaryTag kind)values)s;;let '(_,final):=r in Ok([W 0],final))).
 unfold applyDLineFinish.
 rewrite(restore_call p k[9%nat]"apply_decl"[Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8]
 (Return[Const(W 0)])s(assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)
 (declarationRoutedPayload(ordinaryTag kind)values)).
 2:{ rewrite <-Tag;destruct values as[|a[|b[|c[|d[|e[|f[|g[|h rest]]]]]]]];reflexivity. }
 destruct(invoke p k "apply_decl"(declarationRoutedPayload(ordinaryTag kind)values)s)as[[returned final]|error];cbn[bind];[|reflexivity].
 apply restore_return;reflexivity.
Qed.
End AguaLFrontApplyDLineSlots.
Print Assumptions AguaLFrontApplyDLineSlots.dline_ordinary_tail.
