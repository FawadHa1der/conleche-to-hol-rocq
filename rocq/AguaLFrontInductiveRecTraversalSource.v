(** Pointwise accepted recursor checks compose to the exact source map;
    eleven-word record addressing retains the original modular arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportC X64Words AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector.
Import ListNotations ScanTypes X64Words AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecTraversalSource.
Definition RecordsCheckedFrom{A}(start:nat)(predicate:A->Prop)(records:list A):=
 forall index record,(start<=index)%nat->nth_error records index=Some record->predicate record.
Lemma checked_records_all A predicate(records:list A):RecordsCheckedFrom 0 predicate records->Forall predicate records.
Proof.
 intro Checked;apply Forall_forall;intros record Member;apply In_nth_error in Member as[index Found].
 exact(Checked index record ltac:(lia)Found).
Qed.
Lemma checked_unit_map A(check:A->ExportC.Result unit)records:
 Forall(fun record=>check record=inr tt)records->ExportC.mapM check records=inr(repeat tt(List.length records)).
Proof.
 intro Checked;induction Checked;[reflexivity|].
 cbn[ExportC.mapM List.length repeat];rewrite H;cbn[ExportC.bind];rewrite IHChecked;reflexivity.
Qed.
Lemma rec_address_word base index:add base(mul(W 11)(W(Z.of_nat index)))=recAddress base index.
Proof.
 apply U_injective;rewrite add_unsigned,mul_unsigned;change(U(W 11))with 11.
 unfold recAddress;rewrite !U_W,Zmult_mod_idemp_r,Zplus_mod_idemp_r;reflexivity.
Qed.
Lemma type_address_word base index:add base(mul(W 11)(W(Z.of_nat index)))=typeAddress base index.
Proof. exact(rec_address_word base index). Qed.
End AguaLFrontInductiveRecTraversalSource.
Print Assumptions AguaLFrontInductiveRecTraversalSource.checked_unit_map.
