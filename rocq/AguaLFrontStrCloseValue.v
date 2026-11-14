(** The closing-quote result is independent of any sufficient fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseValue.
Local Opaque word byte U W len8 strCloseStepModel.
Theorem str_close_model_unique f g m classes index x y :
 strCloseModel f m classes index=Some x -> strCloseModel g m classes index=Some y -> x=y.
Proof.
 revert g index;induction f as[|f IH];intros g index First Second;[discriminate|].
 destruct g as[|g];[discriminate|];cbn[strCloseModel]in First,Second.
 destruct(U index<?U(len8 m 243));[|congruence].
 destruct(strCloseStepModel m classes index)as[value|next];[congruence|].
 eapply IH;eassumption.
Qed.
Definition strCloseValue m classes index :=
 match strCloseModel(Datatypes.S(List.length(bytes m 243)))m classes index with
 | Some value=>value | None=>W 0 end.
End AguaLFrontStrCloseValue.
Print Assumptions AguaLFrontStrCloseValue.str_close_model_unique.
