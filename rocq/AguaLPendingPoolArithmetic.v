(** Discharge the arithmetic leaves with their actual generated callees.
    Only calls of the arities checked by PoolSites can reach these cases. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLPendingPoolSites AguaLPendingScratchPool
  AguaLPendingPoolAdd AguaLPendingPoolMul AguaLPendingPoolPow AguaLPendingPoolShift
  AguaLPendingPoolSucc AguaLPendingPoolDiv AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPendingPoolSites AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolArithmetic.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram run.
Local Ltac args4 args Len :=
  change (List.length args = 4) in Len;
  destruct args as [|a [|b [|c [|d [|e xs]]]]]; try discriminate Len.
Local Ltac args2 args Len :=
  change (List.length args = 2) in Len;
  destruct args as [|a [|b [|c xs]]]; try discriminate Len.
Theorem all_operations : Arithmetic.
Proof.
  intros k f args m vs t Allowed Len Run.
  unfold arithmetic in Allowed. rewrite !orb_true_iff in Allowed.
  destruct Allowed as [[[Bin|Pow]|Pred]|Succ].
  - unfold binary in Bin. apply existsb_exists in Bin as [name [Names Equal]].
    apply String.eqb_eq in Equal. subst f.
    change (In name ["nat_add";"nat_sub";"nat_divmod";"nat_land";"nat_lor";
      "nat_mul";"nat_shl";"nat_shr";"nat_xor"]) in Names.
    destruct Names as [E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]];
      subst name; args4 args Len.
    + exact (AguaLPendingPoolAdd.nat_add _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolAdd.nat_sub _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolDiv.divmod _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolAdd.nat_land _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolAdd.nat_lor _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolMul.mul _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolShift.shl _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolShift.shr _ _ _ _ _ _ _ _ Run).
    + exact (AguaLPendingPoolAdd.nat_xor _ _ _ _ _ _ _ _ Run).
  - apply String.eqb_eq in Pow. subst f. change (List.length args = 3) in Len.
    destruct args as [|a [|b [|c [|d xs]]]]; try discriminate Len.
    exact (AguaLPendingPoolPow.pow _ _ _ _ _ _ _ Run).
  - apply String.eqb_eq in Pred. subst f. args2 args Len.
    exact (AguaLPendingPoolSucc.nat_pred_lit _ _ _ _ _ _ Run).
  - apply String.eqb_eq in Succ. subst f. args2 args Len.
    exact (AguaLPendingPoolSucc.nat_succ_lit _ _ _ _ _ _ Run).
Qed.
Corollary worker k v g s vs t :
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) -> Keeps (heap s) (heap t).
Proof. exact (AguaLPendingPoolSites.worker _ _ _ _ _ _ all_operations). Qed.
End AguaLPendingPoolArithmetic.
Print Assumptions AguaLPendingPoolArithmetic.all_operations AguaLPendingPoolArithmetic.worker.
