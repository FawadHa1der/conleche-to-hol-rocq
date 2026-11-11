(** Checked syntax of the actual tier-counter index, and its exact range. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLTier.
Import X64Words X64CompilerBin AguaL AguaLTier.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLProtectedIndex.
Definition counterIndex ca expression := match expression with
  | Binary BAdd (Const base) (Binary BAnd (Var _) (Const mask))=>eqb ca base && eqb mask (W 1)
  | _=>false end.
Local Opaque U W add.
Theorem masked_counter_range ca value : add ca (W (Z.land (U value) 1))=ca \/
  add ca (W (Z.land (U value) 1))=add ca (W 1).
Proof.
  rewrite mask1; pose proof (Z.mod_pos_bound (U value) 2 ltac:(lia)) as Bound.
  assert (Cases:U value mod 2=0 \/ U value mod 2=1) by lia.
  destruct Cases as [Zero|One]; [left; rewrite Zero,add_zero|right; rewrite One]; reflexivity.
Qed.
Theorem counter_index_eval ca expression s value : counterIndex ca expression=true ->
  evalE expression s=Ok value -> value=ca \/ value=add ca (W 1).
Proof.
  destruct expression; try discriminate.
  destruct b; try discriminate; destruct expression1; try discriminate;
    destruct expression2; try discriminate; destruct b; try discriminate;
    destruct expression2_1; try discriminate; destruct expression2_2; try discriminate.
  cbn [counterIndex]; rewrite andb_true_iff; intros [Base Mask]; apply eqb_spec in Base,Mask; subst w w0.
  cbn [evalE evalBin bind]; change (Ok (add ca (W (Z.land (U (locals s n)) 1)))=Ok value -> value=ca \/ value=add ca (W 1)).
  intro Run; injection Run as Same; subst value; apply masked_counter_range.
Qed.
Print Assumptions counter_index_eval.
End AguaLProtectedIndex.
