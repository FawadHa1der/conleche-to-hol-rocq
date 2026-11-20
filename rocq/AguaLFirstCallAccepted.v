(** Recover the actual callee result from first-return-value projection. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe.
Import ListNotations X64Words AguaL AguaLCallReframe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFirstCallAccepted.
Lemma first_call_accepted r values final:firstCallResult r=Ok(values,final)->
 exists returned,r=Ok(returned,final) /\ values=[hd(W 0)returned].
Proof.
 destruct r as[[returned after]|error];cbn[firstCallResult];intro Run;[|discriminate].
 injection Run as Values Final;subst values final;exists returned;split;reflexivity.
Qed.
Lemma invoke_zero_rejected p name args s values final:
 invoke p(exec p O)name args s<>Ok(values,final).
Proof. unfold invoke;destruct(lookup p name);discriminate. Qed.
End AguaLFirstCallAccepted.
