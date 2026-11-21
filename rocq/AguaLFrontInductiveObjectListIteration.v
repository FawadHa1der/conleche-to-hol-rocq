(** Actual object-list iterations derive the closing byte or the exact skip/
    object-append transition; there is no supplied iteration or object call. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListAppend.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListIteration.
Definition IndObjectListKeep s final:=locals final 1=locals s 1/\locals final 3=locals s 3/\locals final 8=locals s 8.
Definition IndObjectListClosed s signal final:=
 signal=Returned[locals s 3;locals s 4;add(locals s 2)(W 1)]/\heap final=heap s/\
 U(locals s 2)<U(len8(heap s)243)/\exists b,getZ(bytes(heap s)243)(U(locals s 2))=Some b/\W(UB b)=W 93.
Definition IndObjectListSkipped s final:=exists b,
 getZ(bytes(heap s)243)(U(locals s 2))=Some b/\W(UB b)<>W 93/\W(UB b)<>W 123/\
 heap final=heap s/\locals final 4=locals s 4/\locals final 2=add(locals s 2)(W 1).
Definition IndObjectListAdded p k s final:=exists b,
 getZ(bytes(heap s)243)(U(locals s 2))=Some b/\W(UB b)=W 123/\
 IndObjectListAppended p k(setLoc s 5(W(UB b)))final.
Definition IndObjectListContinued p k s final:=U(locals s 2)<U(len8(heap s)243)/\
 (IndObjectListSkipped s final\/IndObjectListAdded p k s final).
Local Opaque U W add indObjectListAppend.
Theorem ind_object_list_iteration p k s signal final:
 step p k indObjectListIteration s=Ok(signal,final)->
 IndObjectListClosed s signal final\/(signal=Normal/\IndObjectListKeep s final/\IndObjectListContinued p k s final).
Proof.
 intro Run;cbn[indObjectListIteration step evalE evalC evalCmp bind]in Run.
 destruct(U(len8(heap s)243)<=?U(locals s 2))eqn:End;cbn[bind]in Run;[discriminate|].
 apply Z.leb_gt in End;cbn[step evalE bind]in Run;unfold ld8 in Run.
 destruct(getZ(bytes(heap s)243)(U(locals s 2)))as[b|]eqn:Byte;cbn[mapResult checked bind]in Run;[|discriminate].
 cbn[step evalE evalC evalCmp setLoc heap locals Nat.eqb bind]in Run.
 destruct(eqb(W(UB b))(W 93))eqn:Close;cbn[bind]in Run.
 - cbn[step evalE evalArgs evalBin bind locals setLoc Nat.eqb]in Run;injection Run as Signal Final;subst signal final.
   left;split;[reflexivity|split;[reflexivity|split;[exact End|exists b;split;[exact Byte|apply eqb_spec;exact Close]]]].
 - cbn[locals setLoc Nat.eqb]in Run;destruct(eqb(W(UB b))(W 123))eqn:Object;cbn[bind]in Run.
   + destruct(ind_object_list_append p k(setLoc s 5(W(UB b)))signal final Run)as[Signal Append].
     destruct(ind_object_list_append_locals p k(setLoc s 5(W(UB b)))final Append)as[Kind[Base[Size _]]].
     right;split;[exact Signal|split;[split;[exact Kind|split;assumption]|]].
     split;[exact End|right;exists b;split;[exact Byte|split;[apply eqb_spec;exact Object|exact Append]]].
   + cbn[step evalE evalBin bind locals setLoc Nat.eqb]in Run;injection Run as Signal Final;subst signal final.
     right;split;[reflexivity|split;[repeat split;reflexivity|split;[exact End|left;exists b]]].
     split;[exact Byte|split;[apply eqb_false;exact Close|split;[apply eqb_false;exact Object|repeat split;reflexivity]]].
Qed.
End AguaLFrontInductiveObjectListIteration.
Print Assumptions AguaLFrontInductiveObjectListIteration.ind_object_list_iteration.
