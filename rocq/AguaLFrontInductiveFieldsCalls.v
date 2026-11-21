(** Successful original ind_fields control exposes its real reset, allocation
    and block calls, then its checked physical return loads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveFieldsCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveFieldsCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldsCalls.
Local Opaque invoke exec indFieldsReturn.
Theorem ind_fields_body_calls p fuel s signal final:
 step p(exec p fuel)indFieldsBody s=Ok(signal,final)->
 exists resetValues reset allocationValues allocated objectValues after,
 invoke p(exec p fuel)"if_reset"[]s=Ok(resetValues,reset)/\
 invoke p(exec p fuel)"ifr_alloc"[W 6](setLocs reset[2%nat]resetValues)=Ok(allocationValues,allocated)/\
 invoke p(exec p fuel)"ind_obj"
 [locals(setLocs allocated[1%nat]allocationValues)0;W 4;locals(setLocs allocated[1%nat]allocationValues)1]
 (setLocs allocated[1%nat]allocationValues)=Ok(objectValues,after)/\
 step p(exec p fuel)indFieldsReturn(setLocs after[2%nat]objectValues)=Ok(signal,final).
Proof.
 cbn[indFieldsBody step evalArgs evalE bind];intro Run.
 destruct(invoke p(exec p fuel)"if_reset"[]s)as[[resetValues reset]|error]eqn:Reset;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"ifr_alloc"[W 6](setLocs reset[2%nat]resetValues))as[[allocationValues allocated]|error]eqn:Allocate;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"ind_obj"
 [locals(setLocs allocated[1%nat]allocationValues)0;W 4;locals(setLocs allocated[1%nat]allocationValues)1]
 (setLocs allocated[1%nat]allocationValues))as[[objectValues after]|error]eqn:Object;cbn[bind]in Run;[|discriminate].
 exists resetValues,reset,allocationValues,allocated,objectValues,after;repeat split;assumption.
Qed.
End AguaLFrontInductiveFieldsCalls.
Print Assumptions AguaLFrontInductiveFieldsCalls.ind_fields_body_calls.
