(** Actual type installation exposes every original callee, checked tag store
    and scratch-record load in source order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveTypeInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveTypeInstallCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeInstallCalls.
Local Opaque invoke exec U W add ld64 set64 bound setLocs setHeap.
Theorem ind_type_body_calls p fuel s signal final:
 step p(exec p fuel)indTypeBody s=Ok(signal,final)->
 exists allocationValues allocated n ps ty cvValues installed capsValues after,
 invoke p(exec p fuel)"dind_alloc"[W 20]s=Ok(allocationValues,allocated)/\
 bound(locals(setLocs allocated[1%nat]allocationValues)1)(words(heap(setLocs allocated[1%nat]allocationValues))(tier0 68))=true/\
 ld64(heap(indTypeTagged allocated allocationValues))(tier0 70)(locals(indTypeTagged allocated allocationValues)0)=Ok n/\
 ld64(heap(indTypeTagged allocated allocationValues))(tier0 70)(add(locals(indTypeTagged allocated allocationValues)0)(W 1))=Ok ps/\
 ld64(heap(indTypeTagged allocated allocationValues))(tier0 70)(add(locals(indTypeTagged allocated allocationValues)0)(W 2))=Ok ty/\
 invoke p(exec p fuel)"ind_cv"[add(locals(indTypeTagged allocated allocationValues)1)(W 1);n;ps;ty]
 (indTypeTagged allocated allocationValues)=Ok(cvValues,installed)/\
 invoke p(exec p fuel)"ind_caps"[add(locals(setLocs installed[2%nat]cvValues)1)(W 5)]
 (setLocs installed[2%nat]cvValues)=Ok(capsValues,after)/\
 step p(exec p fuel)(Return[Var 1])(setLocs after[2%nat]capsValues)=Ok(signal,final).
Proof.
 intro Run;unfold indTypeBody in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p(exec p fuel)"dind_alloc"[W 20]s)as[[allocationValues allocated]|error]eqn:Allocate;cbn[bind]in Run;[|discriminate].
 destruct(bound(locals(setLocs allocated[1%nat]allocationValues)1)(words(heap(setLocs allocated[1%nat]allocationValues))(tier0 68)))eqn:Bound;cbn[bind]in Run;[|discriminate].
 change(setHeap(setLocs allocated[1%nat]allocationValues)
 (set64(heap(setLocs allocated[1%nat]allocationValues))(tier0 68)(locals(setLocs allocated[1%nat]allocationValues)1)(W 3)))
 with(indTypeTagged allocated allocationValues)in Run.
 destruct(ld64(heap(indTypeTagged allocated allocationValues))(tier0 70)(locals(indTypeTagged allocated allocationValues)0))as[n|error]eqn:NameRead;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(indTypeTagged allocated allocationValues))(tier0 70)(add(locals(indTypeTagged allocated allocationValues)0)(W 1)))as[ps|error]eqn:ParamsRead;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(indTypeTagged allocated allocationValues))(tier0 70)(add(locals(indTypeTagged allocated allocationValues)0)(W 2)))as[ty|error]eqn:TypeRead;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"ind_cv"[add(locals(indTypeTagged allocated allocationValues)1)(W 1);n;ps;ty]
 (indTypeTagged allocated allocationValues))as[[cvValues installed]|error]eqn:Cv;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"ind_caps"[add(locals(setLocs installed[2%nat]cvValues)1)(W 5)]
 (setLocs installed[2%nat]cvValues))as[[capsValues after]|error]eqn:Caps;cbn[bind]in Run;[|discriminate].
 exists allocationValues,allocated,n,ps,ty,cvValues,installed,capsValues,after;repeat split;assumption.
Qed.
End AguaLFrontInductiveTypeInstallCalls.
Print Assumptions AguaLFrontInductiveTypeInstallCalls.ind_type_body_calls.
