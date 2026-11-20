(** Every selected expr_node branch returns or fails; later branches cannot
    execute after any real constructor result or error. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLTerminal AguaLFrontExprNodeCode.
Import ListNotations X64Words AguaL AguaLTerminal AguaLFrontExprNodeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprNodeTerminal.
Local Opaque word byte U W invoke.
Lemma expr_node_return_terminal p k name args s:Terminal(step p k(exprNodeReturn name args)s).
Proof.
 unfold exprNodeReturn;cbn[step];destruct(evalArgs args s)as[values|error];cbn[bind Terminal];[|exact I].
 destruct(invoke p k name values s)as[[returned after]|error];cbn[bind step evalArgs evalE Terminal];exact I.
Qed.
Lemma expr_node_bvar_terminal p k name s:Terminal(step p k(exprNodeBvar name)s).
Proof.
 unfold exprNodeBvar;cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 1)(W 18446744073709551615));
 cbn[bind step evalE Terminal];[exact I|apply expr_node_return_terminal].
Qed.
Lemma expr_node_sort_terminal p k levelName sortName s:Terminal(step p k(exprNodeSort levelName sortName)s).
Proof.
 unfold exprNodeSort;cbn[step evalArgs evalE bind].
 destruct(invoke p k levelName[locals s 1]s)as[[values after]|error];cbn[bind Terminal];[apply expr_node_return_terminal|exact I].
Qed.
End AguaLFrontExprNodeTerminal.
Print Assumptions AguaLFrontExprNodeTerminal.expr_node_sort_terminal.
