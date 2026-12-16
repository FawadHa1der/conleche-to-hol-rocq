(** Check the original call graph down to the pool-writing primitives,
    with exact call arities. The four div_* helpers and the recursive
    spn_pool are reachable only below their respective primitive. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLInlineBody AguaLArenaPromotionList
  AguaLPendingWorkerLeaves AguaLPendingScratchPool AguaLPendingPoolLists AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaPromotionList
  AguaLPendingWorkerLeaves AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolSites.
Local Notation P := AguaCheckerSourceProgram.
Definition helpers f := existsb (String.eqb f)
  ["div_add";"div_sub";"div_step";"div_shl1";"spn_pool"].
Definition binary f := existsb (String.eqb f)
  ["nat_add";"nat_sub";"nat_divmod";"nat_land";"nat_lor";"nat_mul";"nat_shl";"nat_shr";"nat_xor"].
Definition arithmetic f := binary f || String.eqb f "nat_pow" ||
  String.eqb f "nat_pred_lit" || String.eqb f "nat_succ_lit".
Definition special f := arithmetic f || String.eqb f "rom_lit" || String.eqb f "str_ls1" ||
  String.eqb f "spn_ls".
Definition arity f := if binary f then 4 else if String.eqb f "nat_pow" then 3
  else if String.eqb f "rom_lit" || String.eqb f "str_ls1" then 1 else 2.
Definition rules := PolicyFor 0 (W 0) helpers special
  (fun f es => Nat.eqb (List.length es) (arity f)).
Lemma checked : check rules P = true.
Proof. vm_compute; reflexivity. Qed.
Definition Arithmetic :=
  forall k f args m vs t, arithmetic f = true -> List.length args = arity f ->
  run P k f args m = Ok (vs,t) -> Keeps m t.
Local Opaque AguaCheckerSourceProgram invoke run exec.
Lemma primitive k f args m vs t :
  Arithmetic -> special f = true -> List.length args = arity f ->
  run P k f args m = Ok (vs,t) -> Keeps m t.
Proof.
  intros Math Good Len Run. unfold special in Good.
  rewrite !orb_true_iff in Good. destruct Good as [[[A|Rom]|Str]|Many].
  - exact (Math _ _ _ _ _ _ A Len Run).
  - apply String.eqb_eq in Rom. subst f. change (List.length args = 1) in Len.
    destruct args as [|x [|y xs]]; try discriminate Len.
    exact (AguaLPendingPoolLists.rom _ _ _ _ _ Run).
  - apply String.eqb_eq in Str. subst f. change (List.length args = 1) in Len.
    destruct args as [|x [|y xs]]; try discriminate Len.
    exact (AguaLPendingPoolLists.str _ _ _ _ _ Run).
  - apply String.eqb_eq in Many. subst f. change (List.length args = 2) in Len.
    destruct args as [|x [|y [|z xs]]]; try discriminate Len.
    exact (AguaLPendingPoolLists.many _ _ _ _ _ _ Run).
Qed.
Lemma leaves : Arithmetic -> Leaves rules Keeps.
Proof.
  intros Math k f es args s vs t Leaf Accepted Args Call.
  change (Nat.eqb (List.length es) (arity f) = true) in Accepted. apply Nat.eqb_eq in Accepted.
  rewrite <- (@AguaLInlineBody.eval_args_length es s args Args) in Accepted.
  rewrite invoke_from_run in Call.
  destruct (run P k f args (heap s)) as [[rs out]|e] eqn:Run; [|discriminate].
  inversion Call; subst. exact (primitive _ _ _ _ _ _ Math Leaf Accepted Run).
Qed.
Theorem worker k v g s vs t : Arithmetic ->
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) -> Keeps (heap s) (heap t).
Proof.
  intros Math Run.
  exact (effect rules Keeps checked (fun m t S => same m t (proj1 S) (proj2 S))
    chain (leaves Math) k "check_value_group" [v;g] s vs t eq_refl Run).
Qed.
End AguaLPendingPoolSites.
Print Assumptions AguaLPendingPoolSites.checked AguaLPendingPoolSites.worker.
