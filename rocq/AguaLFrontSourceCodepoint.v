(** Successful physical escape decoding returns a Unicode-sized word.
    The range comes directly from the proved indexed decoder, avoiding
    conversion of the large source-natural bound during elaboration. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontInputSlice AguaLFrontEscapeModel AguaLFrontPhysicalEscape AguaLFrontPhysicalEscapeModular
  ScanFastEscapeOne ScanFastEscapeRange.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeModel AguaLFrontPhysicalEscape AguaLFrontPhysicalEscapeModular.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceCodepoint.
Local Opaque word byte U W eqb.
Theorem physical_escape_codepoint m ending index ok cp next :
  frontRemaining m ending index<>[] ->
  escapeOneModel m ending index=[ok;cp;next] -> eqb ok(W 0)=false -> U cp<1114112.
Proof.
  intros Nonempty Decode Valid.
  assert(Inside:(Z.to_nat(U index)<List.length(firstn(Z.to_nat(U ending))(frontInput m)))%nat).
  { unfold frontRemaining in Nonempty;apply Nat.lt_nge;intro Outside;apply Nonempty;apply skipn_all2;exact Outside. }
  pose proof(physical_escape_no_room m(Z.to_nat(U ending))(Z.to_nat(U index))
    ltac:(rewrite Z2Nat.id by apply(U_range _);apply(U_range _))Inside)as Bridge.
  rewrite !Z2Nat.id in Bridge by apply(U_range _);rewrite !W_U in Bridge;rewrite Bridge in Decode.
  destruct(ScanFastEscapeOne.escape(firstn(Z.to_nat(U ending))(frontInput m))(Z.to_nat(U index)))
    as[[value cursor]|]eqn:Read;cbn[indexedEscapeWords]in Decode.
  - injection Decode as Flag CP Next;subst cp.
    pose proof(ScanFastEscapeRange.success _ _ _ _ Read)as Range.
    rewrite word_constant_value by(unfold wordModulus;lia);lia.
  - injection Decode as Flag CP Next;subst ok;rewrite X64Words.eqb_refl in Valid;discriminate.
Qed.
Print Assumptions physical_escape_codepoint.
End AguaLFrontSourceCodepoint.
