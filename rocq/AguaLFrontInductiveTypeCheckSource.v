(** Source unsafe/type-parameter checks follow the exact accepted record
    predicates; parser limits bound the parameter value selected by the head. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaLFrontInductiveTypeLimits AguaLFrontInductiveTypeVector.
Import ListNotations ScanTypes X64Words AguaLFrontInductiveTypeLimits AguaLFrontInductiveTypeVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeCheckSource.
Definition firstTypeParams records:=hd 0%nat(map typeNumParams records).
Theorem safe_source records:Forall(fun record=>typeIsUnsafe record=false)records->existsb typeIsUnsafe records=false.
Proof. intro Safe;induction Safe;[reflexivity|cbn[existsb];rewrite H;exact IHSafe]. Qed.
Theorem parameters_source records params:Forall(fun record=>typeNumParams record=params)records->
 forallb(Nat.eqb params)(map typeNumParams records)=true.
Proof. intro Params;induction Params;[reflexivity|cbn[map forallb];rewrite H,Nat.eqb_refl;exact IHParams]. Qed.
Theorem first_parameters_limit records:Forall TypeLimits records->Z.of_nat(firstTypeParams records)<1000000000000000000.
Proof.
 intro Limits;destruct records as[|record records];[unfold firstTypeParams;cbn;lia|].
 inversion Limits as[|head tail Limit Rest];subst;cbn[firstTypeParams map hd].
 exact(Limit 9%nat ltac:(lia)).
Qed.
Lemma first_type_address base:typeAddress base 0=base.
Proof. unfold typeAddress;change(W(U base+0)=base);rewrite Z.add_0_r;apply W_U. Qed.
End AguaLFrontInductiveTypeCheckSource.
Print Assumptions AguaLFrontInductiveTypeCheckSource.first_parameters_limit.
