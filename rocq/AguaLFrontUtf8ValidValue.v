(** Sufficient-fuel UTF-8 validation has a unique result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontUtf8ValidCode.
Import ListNotations X64Words AguaL AguaLFrontUtf8ValidCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidValue.
Local Opaque word byte U W utf8ValidStepModel.
Theorem utf8_valid_model_unique f g m classes index ending x y:
 utf8ValidModel f m classes index ending=Some x ->
 utf8ValidModel g m classes index ending=Some y ->x=y.
Proof.
 revert g index;induction f as[|f IH];intros g index First Second;[discriminate|].
 destruct g as[|g];[discriminate|];cbn[utf8ValidModel]in First,Second.
 destruct(U index<?U ending);[|congruence].
 destruct(utf8ValidStepModel m classes index ending)as[value|next];[congruence|].
 eapply IH;eassumption.
Qed.
Definition utf8ValidValue m classes index ending:=
 match utf8ValidModel(2+List.length(bytes m 243))m classes index ending with
 |Some value=>value|None=>W 0 end.
End AguaLFrontUtf8ValidValue.
Print Assumptions AguaLFrontUtf8ValidValue.utf8_valid_model_unique.
