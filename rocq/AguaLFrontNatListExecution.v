(** Complete emitted natural-list validator execution, from its guarded
    opening bracket through the finite loop and exact two-word return. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontSkipCode
 AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber AguaLFrontNatListIteration.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontSkipCode
 AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber AguaLFrontNatListIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListExecution.
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_loop p fuel numName digitsName s q t:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 exec p fuel(natListLoop numName)s=Ok(q,t) ->
 natListFuel fuel(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat)=Some(natListReturn q) /\
 heap t=heap s /\ q<>Broke.
Proof.
 intros Number Digits;revert s q t;induction fuel as[|fuel IH];intros s q t Run;[discriminate|].
 change(step p(exec p fuel)(natListLoop numName)s=Ok(q,t))in Run.
 unfold natListLoop in Run;cbn[step evalC evalE evalCmp bind]in Run.
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind]in Run.
 - destruct(step p(exec p fuel)(natListBody numName)s)as[[r u]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(nat_list_body p fuel numName digitsName s r u Number Digits Inside Body)as[Memory Post].
   cbn[natListFuel];destruct(natListNext(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat))
   as[values|index count want]eqn:Next.
   + cbn in Post;subst r;inversion Run;subst;repeat split;auto;discriminate.
   + destruct Post as[Normal[Index[Count Want]]];subst r.
     change(exec p fuel(natListLoop numName)u=Ok(q,t))in Run.
     destruct(IH u q t Run)as[Result[Final Kind]];rewrite Memory,Index,Count,Want in Result;
     repeat split;auto;congruence.
 - inversion Run;subst;cbn[natListFuel];split.
   + unfold natListNext;rewrite Inside;reflexivity.
   + split;[reflexivity|discriminate].
Qed.
Theorem nat_list_invoke p fuel name numName digitsName s index values final:
 lookup p name=Some(exactNatList numName) ->lookup p numName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p fuel)name[index]s=Ok(values,final) ->
 natListModel fuel(heap s)index=Some values /\ final=s.
Proof.
 intros Name Number Digits Run;unfold invoke in Run;rewrite Name in Run;destruct fuel;[discriminate|].
 change(bind(step p(exec p fuel)(natListBodyEntry numName)(State(heap s)(localsInit[index])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 unfold natListBodyEntry,natListGuard in Run;cbn[step evalC evalE evalCmp bind locals localsInit nth heap]in Run.
 unfold natListModel;destruct(U index<?U(len8(heap s)243));cbn[bind andb]in Run|-*.
 - unfold ld8,mapResult,checked in Run;
   destruct(getZ(bytes(heap s)243)(U index))as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate].
   unfold getD;rewrite Read;destruct(eqb(W(UB value))(W 91));cbn[bind]in Run.
   + unfold natListIncrement in Run;cbn[step evalE evalBin bind]in Run.
     cbn[locals localsInit nth]in Run.
     set(start:=setLoc(setLoc(State(heap s)(localsInit[index]))0(add index(W 1)))2(W 1))in *.
     destruct(step p(exec p fuel)(natListLoop numName)start)as[[q t]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
     pose proof(nat_list_loop p(Datatypes.S fuel)numName digitsName start q t Number Digits Loop)as[Result[Memory Kind]].
     unfold start in Result,Memory;cbn[heap locals localsInit nth setLoc Nat.eqb]in Result,Memory.
     destruct q.
     * rewrite nat_list_fail in Run;cbn[bind retVal]in Run;cbn[natListReturn]in Result;
       inversion Run;subst;split;[exact Result|rewrite Memory;destruct s;reflexivity].
     * contradiction.
     * cbn[bind retVal]in Run;cbn[natListReturn]in Result;
       inversion Run;subst;split;[exact Result|rewrite Memory;destruct s;reflexivity].
   + cbn[step bind]in Run;rewrite nat_list_fail in Run;cbn[bind retVal]in Run;
     inversion Run;subst;split;[reflexivity|destruct s;reflexivity].
 - cbn[step bind]in Run;rewrite nat_list_fail in Run;cbn[bind retVal]in Run;
   inversion Run;subst;split;[reflexivity|destruct s;reflexivity].
Qed.
End AguaLFrontNatListExecution.
Print Assumptions AguaLFrontNatListExecution.nat_list_invoke.
