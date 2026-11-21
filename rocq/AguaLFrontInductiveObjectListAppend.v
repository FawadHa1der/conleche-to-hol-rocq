(** Successful original object-list append derives both actual allocator and
    object calls, constructor initialization, cursor progress and counter update. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontDeclMemberNatural
 AguaLFrontInductiveMemberReframe AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListFlags.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontDeclMemberNatural
 AguaLFrontInductiveMemberReframe AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListFlags.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListAppend.
Definition IndObjectListAppended p k s final:=exists allocatedValues allocated values after,
 invoke p k "fld_alloc"[locals s 1;locals s 8]s=Ok(allocatedValues,allocated)/\
 invoke p k "ind_obj"[locals s 2;locals s 1;hd(W 0)allocatedValues]
 (State(indObjectFlagsMemory(heap allocated)(locals s 1)(hd(W 0)allocatedValues))(locals s))=Ok(values,after)/\
 U(locals s 2)<U(hd(W 0)values)/\
 final=setLoc(setLoc(setLoc(setLoc(State(heap after)(locals s))7(hd(W 0)allocatedValues))6(hd(W 0)values))
 4(add(locals s 4)(W 1)))2(hd(W 0)values).
Local Opaque U W add bound set64 eqb indObjectListFlags.
Theorem ind_object_list_append p k s signal final:
 step p k indObjectListAppend s=Ok(signal,final)->signal=Normal/\IndObjectListAppended p k s final.
Proof.
 intro Run;cbn[indObjectListAppend step evalE evalArgs bind]in Run.
 destruct(invoke p k "fld_alloc"[locals s 1;locals s 8]s)as[[allocatedValues allocated]|error]eqn:Allocate;
 cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p k "fld_alloc"[locals s 1;locals s 8]s allocatedValues allocated Allocate)as AllocatedLocals.
 cbn[setLocs hd tl step]in Run.
 destruct(step p k indObjectListFlags(setLoc allocated 7(hd(W 0)allocatedValues)))as[[flags padded]|error]eqn:Flags;
 cbn[bind]in Run;[|discriminate].
 destruct(ind_object_flags p k _ flags padded Flags)as[Signal[Padded _]];subst flags padded.
 normalize_constants Run;rewrite AllocatedLocals in Run;normalize_constants Run.
 match type of Run with context[invoke ?program ?interpreter "ind_obj" ?args(State ?memory ?ls)]=>
 pose proof(member_invoke_reframe program interpreter "ind_obj"args(State memory(locals s))ls)as Reframe;
 cbn[heap]in Reframe;rewrite Reframe in Run end.
 destruct(invoke p k "ind_obj"[locals s 2;locals s 1;hd(W 0)allocatedValues]
 (State(indObjectFlagsMemory(heap allocated)(locals s 1)(hd(W 0)allocatedValues))(locals s)))
 as[[values after]|error]eqn:Object;normalize_constants Run;[|discriminate].
 destruct(U(hd(W 0)values)<=?U(locals s 2))eqn:Progress;normalize_constants Run;[discriminate|].
 apply Z.leb_gt in Progress;injection Run as Signal Final;subst signal final.
 split;[reflexivity|unfold IndObjectListAppended;exists allocatedValues,allocated,values,after].
 split;[exact Allocate|split;[exact Object|split;[exact Progress|reflexivity]]].
Qed.
Theorem ind_object_list_append_locals p k s final:
 IndObjectListAppended p k s final->locals final 1=locals s 1/\locals final 3=locals s 3/\locals final 8=locals s 8/\
 locals final 4=add(locals s 4)(W 1)/\U(locals s 2)<U(locals final 2).
Proof.
 intros[allocatedValues[allocated[values[after[Allocate[Object[Progress ->]]]]]]].
 cbn[locals setLoc Nat.eqb];repeat split;try reflexivity;exact Progress.
Qed.
End AguaLFrontInductiveObjectListAppend.
Print Assumptions AguaLFrontInductiveObjectListAppend.ind_object_list_append.
