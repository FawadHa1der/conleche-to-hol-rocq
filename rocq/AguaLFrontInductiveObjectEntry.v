(** Original object entry initializes the real cursor/comma state and derives
    a complete source-key history, bounded endpoint and scratch-only effects. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectEntry.
Local Opaque U W add indObjectLoop.
Theorem ind_object_body p calls fuel s signal final:
 IndObjectLexicalLookups p->WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 step p(exec p fuel)indObjectBody s=Ok(signal,final)->exists count position,
 IndObjectTrace p(setLoc(setLoc s 0(add(locals s 0)(W 1)))3(W 1))true count signal final/\
 signal=Returned[add(W(Z.of_nat position))(W 1)]/\(position<List.length(frontInput(heap s)))%nat/\
 WordStoreFrame[70;71]%nat(heap s)(heap final).
Proof.
 intros Lookups Safe Member Size Run;cbn[indObjectBody step evalE evalBin bind locals setLoc Nat.eqb]in Run.
 set(ready:=setLoc(setLoc s 0(add(locals s 0)(W 1)))3(W 1))in *.
 destruct(step p(exec p fuel)indObjectLoop ready)as[[r middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)indObjectLoop ready=Ok(r,middle))in Loop.
 destruct(ind_object_loop_trace p calls Lookups Safe Member(Datatypes.S fuel)ready true r middle eq_refl Size Loop)
 as[count Trace].
 destruct(ind_object_trace_return p ready true count r middle Trace)as[Frame[position[Returned Bound]]].
 subst r;cbn[bind]in Run;injection Run as Signal Final;subst signal final.
 exists count,position;split;[exact Trace|split;[reflexivity|split;assumption]].
Qed.
Theorem ind_object_result p calls fuel name s start kind base returned final:
 lookup p name=Some exactIndObject->IndObjectLexicalLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 invoke p(exec p fuel)name[start;kind;base]s=Ok(returned,final)->
 locals final=locals s/\WordStoreFrame[70;71]%nat(heap s)(heap final)/\exists position,
 returned=[add(W(Z.of_nat position))(W 1)]/\(position<List.length(frontInput(heap s)))%nat/\
 U(add(W(Z.of_nat position))(W 1))=Z.of_nat(Datatypes.S position)/\
 Z.of_nat(Datatypes.S position)<wordModulus.
Proof.
 intros Code Lookups Safe Member Size Run;apply invoke_body with(fd:=exactIndObject)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)indObjectBody(State(heap s)(localsInit[start;kind;base]))=Ok(signal,last))in Body.
 destruct(ind_object_body p calls fuel(State(heap s)(localsInit[start;kind;base]))signal last Lookups Safe Member Size Body)
 as[count[position[Trace[Signal[Bound Frame]]]]].
 subst signal final;cbn[retVal]in Returned;split;[reflexivity|split;[exact Frame|exists position]].
 split;[exact Returned|split;[exact Bound|]].
 cbn[heap]in Bound.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(EndBound:Z.of_nat(Datatypes.S position)<wordModulus)by lia.
 split;[|exact EndBound].
 assert(Encoded:U(W(Z.of_nat position))=Z.of_nat position)by(rewrite U_W,Z.mod_small;lia).
 rewrite add_unsigned,Encoded;change(U(W 1))with 1;rewrite Z.mod_small by lia;lia.
Qed.
End AguaLFrontInductiveObjectEntry.
Print Assumptions AguaLFrontInductiveObjectEntry.ind_object_body.
Print Assumptions AguaLFrontInductiveObjectEntry.ind_object_result.
