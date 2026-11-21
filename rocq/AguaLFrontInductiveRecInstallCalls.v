(** Original permanent recursor execution exposes real allocation, checked
    tag and source-record loads, actual rule/CV calls, and its final stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveRecInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveRecInstallCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecInstallCalls.
Local Opaque invoke exec U W add ld64 set64 bound setLocs setHeap.
Theorem ind_rec_body_calls p fuel s signal final:
 step p(exec p fuel)indRecBody s=Ok(signal,final)->
 exists allocationValues allocated pointer count ruleValues ruled n ps ty cvValues installed,
 invoke p(exec p fuel)"dind_alloc"[W 9]s=Ok(allocationValues,allocated)/\
 bound(locals(setLocs allocated[1%nat]allocationValues)1)(words(heap(setLocs allocated[1%nat]allocationValues))(tier0 68))=true/\
 ld64(heap(indRecTagged allocated allocationValues))(tier0 70)(add(locals(indRecTagged allocated allocationValues)0)(W 9))=Ok pointer/\
 ld64(heap(indRecTagged allocated allocationValues))(tier0 70)(add(locals(indRecTagged allocated allocationValues)0)(W 10))=Ok count/\
 invoke p(exec p fuel)"ind_rules"[pointer;count](indRecTagged allocated allocationValues)=Ok(ruleValues,ruled)/\
 ld64(heap(setLocs ruled[3%nat;4%nat]ruleValues))(tier0 70)(locals(setLocs ruled[3%nat;4%nat]ruleValues)0)=Ok n/\
 ld64(heap(setLocs ruled[3%nat;4%nat]ruleValues))(tier0 70)(add(locals(setLocs ruled[3%nat;4%nat]ruleValues)0)(W 1))=Ok ps/\
 ld64(heap(setLocs ruled[3%nat;4%nat]ruleValues))(tier0 70)(add(locals(setLocs ruled[3%nat;4%nat]ruleValues)0)(W 2))=Ok ty/\
 invoke p(exec p fuel)"ind_cv"[add(locals(setLocs ruled[3%nat;4%nat]ruleValues)1)(W 1);n;ps;ty]
 (setLocs ruled[3%nat;4%nat]ruleValues)=Ok(cvValues,installed)/\
 step p(exec p fuel)indRecTail(setLocs installed[2%nat]cvValues)=Ok(signal,final).
Proof.
 intro Run;unfold indRecBody in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p(exec p fuel)"dind_alloc"[W 9]s)as[[allocationValues allocated]|error]eqn:Allocate;cbn[bind]in Run;[|discriminate].
 destruct(bound(locals(setLocs allocated[1%nat]allocationValues)1)(words(heap(setLocs allocated[1%nat]allocationValues))(tier0 68)))eqn:Bound;cbn[bind]in Run;[|discriminate].
 change(setHeap(setLocs allocated[1%nat]allocationValues)
 (set64(heap(setLocs allocated[1%nat]allocationValues))(tier0 68)(locals(setLocs allocated[1%nat]allocationValues)1)(W 5)))
 with(indRecTagged allocated allocationValues)in Run.
 destruct(ld64(heap(indRecTagged allocated allocationValues))(tier0 70)(add(locals(indRecTagged allocated allocationValues)0)(W 9)))as[pointer|error]eqn:Pointer;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(indRecTagged allocated allocationValues))(tier0 70)(add(locals(indRecTagged allocated allocationValues)0)(W 10)))as[count|error]eqn:Count;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"ind_rules"[pointer;count](indRecTagged allocated allocationValues))as[[ruleValues ruled]|error]eqn:Rules;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(setLocs ruled[3%nat;4%nat]ruleValues))(tier0 70)(locals(setLocs ruled[3%nat;4%nat]ruleValues)0))as[n|error]eqn:Name;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(setLocs ruled[3%nat;4%nat]ruleValues))(tier0 70)(add(locals(setLocs ruled[3%nat;4%nat]ruleValues)0)(W 1)))as[ps|error]eqn:Params;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(setLocs ruled[3%nat;4%nat]ruleValues))(tier0 70)(add(locals(setLocs ruled[3%nat;4%nat]ruleValues)0)(W 2)))as[ty|error]eqn:TypeRead;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"ind_cv"[add(locals(setLocs ruled[3%nat;4%nat]ruleValues)1)(W 1);n;ps;ty]
 (setLocs ruled[3%nat;4%nat]ruleValues))as[[cvValues installed]|error]eqn:Cv;cbn[bind]in Run;[|discriminate].
 exists allocationValues,allocated,pointer,count,ruleValues,ruled,n,ps,ty,cvValues,installed;repeat split;assumption.
Qed.
End AguaLFrontInductiveRecInstallCalls.
Print Assumptions AguaLFrontInductiveRecInstallCalls.ind_rec_body_calls.
