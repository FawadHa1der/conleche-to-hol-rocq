(** A named former can retain its original family while its parameter and
    index telescopes are read in a larger environment. Only those finite
    domain readings move; the family value itself remains frozen. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics
  HoleFrame InductiveValueTransfer GeneratedMajorReading.
Unset Implicit Arguments.
Module FrozenFormerReading.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Theorem transfer:forall pds ids,
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi pds->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi ids->forall base u family,
  GeneratedMajorReading.former C M H cval env phi base pds ids u family=
  GeneratedMajorReading.former C M H cval' env' phi base pds ids u family.
Proof.
  intros pds ids hp hi base u family;unfold GeneratedMajorReading.former.
  apply(InductiveValueTransfer.holeFam_transfer C M H cval cval' env env' phi phi pds hp);[intro;reflexivity|].
  intro ps;apply(InductiveValueTransfer.holeFam_transfer C M H cval cval' env env' phi phi ids hi).
  - intro i;reflexivity.
  - intro ys;reflexivity.
Qed.
End Transfer.
End FrozenFormerReading.
Print Assumptions FrozenFormerReading.transfer.
