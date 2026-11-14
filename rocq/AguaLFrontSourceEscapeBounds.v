(** Successful actual escape decoding stays inside the supplied physical
    input interval.  The proof uses the audited ordered-failure scanner bridge. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontEscapeModel AguaLFrontPhysicalEscape AguaLFrontPhysicalEscapeModular
  ScanFastEscapeOne ScanFastEscapeBounds.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontEscapeModel AguaLFrontPhysicalEscape AguaLFrontPhysicalEscapeModular.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceEscapeBounds.
Local Opaque word byte U W eqb.
Theorem physical_escape_bounds m ending index ok cp next :
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U index<U ending ->
  escapeOneModel m ending index=[ok;cp;next] -> eqb ok(W 0)=false ->
  U index+2<=U next<=U ending.
Proof.
  intros End Before Model Valid.
  pose proof(U_range ending)as EndRange;pose proof(U_range index)as IndexRange.
  assert(Length:List.length(firstn(Z.to_nat(U ending))(frontInput m))=Z.to_nat(U ending)).
  { rewrite firstn_length;unfold frontInput;rewrite map_length;apply Nat.min_l;lia. }
  pose proof(physical_escape_no_room m (Z.to_nat(U ending))(Z.to_nat(U index))
    ltac:(rewrite Z2Nat.id by apply(U_range _);apply(U_range _))ltac:(rewrite Length;lia))as Bridge.
  rewrite !Z2Nat.id in Bridge by apply(U_range _);rewrite !W_U in Bridge.
  rewrite Bridge in Model.
  destruct(ScanFastEscapeOne.escape(firstn(Z.to_nat(U ending))(frontInput m))(Z.to_nat(U index)))
    as[[value cursor]|]eqn:Read;cbn[indexedEscapeWords]in Model.
  - injection Model as OK CP Next;subst next.
    pose proof(ScanFastEscapeBounds.success _ _ _ _ Read)as[Lower Upper];rewrite Length in Upper.
    rewrite word_constant_value by(pose proof(U_range ending);lia).
    pose proof(U_range ending);pose proof(U_range index);lia.
  - injection Model as OK CP Next;subst ok;rewrite X64Words.eqb_refl in Valid;discriminate.
Qed.
Print Assumptions physical_escape_bounds.
End AguaLFrontSourceEscapeBounds.
