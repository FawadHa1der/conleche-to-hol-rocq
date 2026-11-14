(** Checked scalar reads in read_nat are safe below an in-bounds endpoint.
    No decimal-digit assumption is needed for operational termination. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontReadNatCode AguaLFrontReadNatScalar.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontReadNatCode AguaLFrontReadNatScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatSafe.
Local Opaque word byte U W B UB add sub mul evalBin.
Definition scalarBodyResult s:=
 if U(locals s 1%nat)<=?U(locals s 0%nat)then(Returned[locals s 2%nat],s)
 else(Normal,setLoc(setLoc s 2(decimalStep(heap s)(locals s 0%nat)(locals s 2%nat)))
  0(add(locals s 0%nat)(W 1))).
Theorem scalar_body_complete p k s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 step p k readNatLoopBody s=Ok(scalarBodyResult s).
Proof.
 intro Size;unfold scalarBodyResult,readNatLoopBody,decimalStepExpr;
 cbn[step evalC evalE evalCmp evalArgs bind].
 destruct(U(locals s 1%nat)<=?U(locals s 0%nat))eqn:Done;
 cbn[step evalE evalArgs bind setLoc locals heap Nat.eqb];[reflexivity|].
 apply Z.leb_gt in Done;pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[value Read].
 unfold ld8,mapResult,checked;rewrite Read;cbn[bind step evalE setLoc locals Nat.eqb].
 unfold decimalStep,getD;rewrite Read;reflexivity.
Qed.
End AguaLFrontReadNatSafe.
Print Assumptions AguaLFrontReadNatSafe.scalar_body_complete.
