(** Successful original nat_mad execution computes the full unbounded
    multiply/add value of the actual initial/final pool limbs and final carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLFrontNatLiteralArithmeticCode AguaLFrontNatMadWords AguaLFrontNatMadModel AguaLFrontNatMadPhysical AguaLFrontNatPoolSlice AguaLFrontNatMadInvoke.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLFrontNatLiteralArithmeticCode AguaLFrontNatMadWords AguaLFrontNatMadModel AguaLFrontNatMadPhysical AguaLFrontNatPoolSlice AguaLFrontNatMadInvoke.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadValue.
Local Opaque U W add poolIndex poolTier poolRead.
Theorem nat_mad_model_value fuel m offset length multiplier carry value final:
 U(poolIndex offset)+U length<1099511627776->
 natMadModel fuel m offset length multiplier carry(W 0)(poolTier offset)(poolIndex offset)=Some(value,final)->
 limbValueZ(poolWords final offset length)+wordModulus^(U length)*U value=
 limbValueZ(poolWords m offset length)*U multiplier+U carry.
Proof.
 intros Fits Model;set(xs:=poolWords m offset length).
 assert(Length:U length=Z.of_nat(List.length xs))by(unfold xs;rewrite pool_words_length,Z2Nat.id;[reflexivity|pose proof(U_range length);lia]).
 destruct(nat_mad_physical xs fuel m offset length multiplier carry 0 value final Length ltac:(cbn[Nat.add];rewrite <-Length;exact Fits)(pool_words_slice m offset length)Model)
 as(ys & Words & Slice & Prefix).
 assert(Output:poolWords final offset length=ys).
 { apply pool_slice_words;[rewrite(mad_words_length xs multiplier carry ys value Words);exact Length|exact Slice]. }
 rewrite Output,Length;exact(mad_words_value xs multiplier carry ys value Words).
Qed.
Theorem nat_mad_invoke_value p name fuel s offset length multiplier carry returned final:
 lookup p name=Some exactNatMad->U(poolIndex offset)+U length<1099511627776->
 invoke p(exec p fuel)name[offset;length;multiplier;carry]s=Ok(returned,final)->
 locals final=locals s /\exists value,returned=[value] /\
 limbValueZ(poolWords(heap final)offset length)+wordModulus^(U length)*U value=
 limbValueZ(poolWords(heap s)offset length)*U multiplier+U carry.
Proof.
 intros Lookup Fits Run;destruct(nat_mad_invoke p name fuel s offset length multiplier carry returned final Lookup Run)as[Locals[value[Values Model]]].
 split;[exact Locals|exists value;split;[exact Values|exact(nat_mad_model_value _ _ _ _ _ _ _ _ Fits Model)]].
Qed.
End AguaLFrontNatMadValue.
Print Assumptions AguaLFrontNatMadValue.nat_mad_invoke_value.
