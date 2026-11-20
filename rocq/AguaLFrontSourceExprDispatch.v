(** Every directly parsed expression payload forces the actual expression
    application branch of the whole line driver. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineSelectedRun AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontLineSelectedRun AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceExprDispatch.
Lemma source_expr_tag m i record tag index a b c:
 LineOutputWords m(LRExpr i record)tag index a b c->7<U tag.
Proof.
 intros[Index Payload];destruct record;cbn[LinePayloadWords]in Payload;destruct Payload as[Tag Rest];rewrite Tag;vm_compute;reflexivity.
Qed.
Local Opaque word byte U W invoke.
Theorem front_line_selected_expr p k declName recName exprName start values s:
 7<U(nth 1 values(W 0))->
 frontLineSelected p k declName recName exprName start values s=
 invoke p k exprName[nth 1 values(W 0);nth 2 values(W 0);nth 3 values(W 0);nth 4 values(W 0);nth 5 values(W 0)]s.
Proof.
 intro Tag;unfold frontLineSelected;rewrite(proj2(Z.eqb_neq (U(nth 1 values(W 0))) 0)ltac:(lia)),
 (proj2(Z.leb_gt (U(nth 1 values(W 0))) 7)ltac:(lia));reflexivity.
Qed.
End AguaLFrontSourceExprDispatch.
Print Assumptions AguaLFrontSourceExprDispatch.front_line_selected_expr.
