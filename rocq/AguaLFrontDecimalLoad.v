(** Actual little-endian input load as eight physical byte lanes.  The
    equality also covers zero padding; the executed load separately checks
    that all eight bytes exist. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayMemory AguaLArenaHandleBitOps AguaLFrontDecimalSwar.
Import ListNotations X64Words AguaL AguaLArrayMemory AguaLArenaHandleBitOps AguaLFrontDecimalSwar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalLoad.
Local Opaque word byte U W UB B.
Lemma first8_packed xs : leBytes(firstn 8 xs)=
 packed8(UB(nth 0 xs(B 0)))(UB(nth 1 xs(B 0)))(UB(nth 2 xs(B 0)))(UB(nth 3 xs(B 0)))
 (UB(nth 4 xs(B 0)))(UB(nth 5 xs(B 0)))(UB(nth 6 xs(B 0)))(UB(nth 7 xs(B 0))).
Proof.
 do 8(destruct xs as[|? xs];[cbn[firstn leBytes nth];unfold packed8;change(UB(B 0))with 0;ring|]).
 cbn[firstn leBytes nth];unfold packed8;ring.
Qed.
Lemma packed_bytes_bound x0 x1 x2 x3 x4 x5 x6 x7 :
 0<=packed8(UB x0)(UB x1)(UB x2)(UB x3)(UB x4)(UB x5)(UB x6)(UB x7)<wordModulus.
Proof.
 pose proof(UB_range x0);pose proof(UB_range x1);pose proof(UB_range x2);pose proof(UB_range x3);
 pose proof(UB_range x4);pose proof(UB_range x5);pose proof(UB_range x6);pose proof(UB_range x7);
 unfold packed8,wordModulus;lia.
Qed.
Lemma nth_skip_bytes xs i j : nth j(skipn i xs)(B 0)=nth(i+j)xs(B 0).
Proof. revert xs;induction i;intros[|b xs];[destruct j;reflexivity|reflexivity|destruct j;reflexivity|cbn[skipn nth Nat.add];apply IHi]. Qed.
Theorem le64_packed xs i :
 U(le64 xs(Z.of_nat i))=
 packed8(UB(nth i xs(B 0)))(UB(nth(i+1)xs(B 0)))(UB(nth(i+2)xs(B 0)))(UB(nth(i+3)xs(B 0)))
 (UB(nth(i+4)xs(B 0)))(UB(nth(i+5)xs(B 0)))(UB(nth(i+6)xs(B 0)))(UB(nth(i+7)xs(B 0))).
Proof.
 unfold le64;rewrite first8_packed;rewrite word_constant_value by apply packed_bytes_bound.
 rewrite skipZ_nat;rewrite !nth_skip_bytes,Nat.add_0_r;reflexivity.
Qed.
Print Assumptions le64_packed.
End AguaLFrontDecimalLoad.
