(** Source-key observations and exact register effects of original object
    iteration. Actual field calls are retained in the derived transition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyOracle AguaLFrontSourceMemberView.
Import ListNotations X64Words AguaL AguaLFrontKeyOracle AguaLFrontSourceMemberView.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectStepModel.
Definition indObjectFieldAfter s memory values position key start:=
 setLoc(setLoc(setLoc(State memory(locals(setLocs s[4%nat;5%nat;3%nat;6%nat;7%nat]
 [W 2;W(Z.of_nat position);W 1;W(Z.of_nat(keyCode key));W(Z.of_nat start)])))8(hd(W 0)values))0(hd(W 0)values))3(W 0).
Definition IndObjectStepResult p fuel s view signal final:=match view with
 |MemberBad=>False
 |MemberClose position want=>signal=Returned[add(W(Z.of_nat position))(W 1)]/\heap final=heap s
 |MemberField position key start=>signal=Normal/\exists values after,
 invoke p(exec p fuel)"ind_member"[locals s 1;locals s 2;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(values,after)/\
 U(W(Z.of_nat position))<U(hd(W 0)values)/\final=indObjectFieldAfter s(heap after)values position key start
 end.
Theorem ind_object_field_registers s memory values position key start:
 let final:=indObjectFieldAfter s memory values position key start in
 heap final=memory/\locals final 0=hd(W 0)values/\locals final 1=locals s 1/\locals final 2=locals s 2/\locals final 3=W 0.
Proof. cbn[indObjectFieldAfter setLocs setLoc heap locals Nat.eqb hd tl];repeat split;reflexivity. Qed.
End AguaLFrontInductiveObjectStepModel.
