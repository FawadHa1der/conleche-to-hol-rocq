(** The actual metadata wrapper supplies its real intern invocation. Its tail
    can only write the designated metadata array and retains the returned handle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState AguaLMkPackedCode
 AguaLHeapReadOnly AguaLMetadataFrame AguaLMetadataEffects.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLMkPackedCode
 AguaLHeapReadOnly AguaLMetadataFrame AguaLMetadataEffects.
Unset Implicit Arguments.
Module AguaLMkPackedAccepted.
Local Opaque U W invoke exec mkPackedGuard mkPackedCounts.
Theorem mk_packed_tail_accepted column readName fd p fuel first second update s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb column 5 readName update=true->
 step p(exec p fuel)(mkPackedTail first second update)s=Ok(r,final)->
 r=Returned[locals s 5] /\MetadataFrame column(heap s)(heap final).
Proof.
 intros Lookup ReadOnly Safe Run;unfold mkPackedTail in Run;rewrite step_sequence in Run.
 destruct(step p(exec p fuel)(Ite(Compare Ne(mkPackedCounts first second)(Var 4))update Skip)s)
 as[[signal mid]|error]eqn:Updated;cbn[bind]in Run;[|discriminate].
 destruct(metadata_step_frame column 5 readName fd p fuel(Ite(Compare Ne(mkPackedCounts first second)(Var 4))update Skip)s signal mid
 Lookup ReadOnly ltac:(cbn[metadataSafeb];rewrite Safe;reflexivity)Updated)as[Signal[Keep Frame]];subst signal.
 cbn[step evalArgs evalE bind]in Run;injection Run as Signal State;subst r final;rewrite Keep;split;[reflexivity|exact Frame].
Qed.
Theorem mk_packed_body_accepted column readName fd p fuel internName first second update s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb column 5 readName update=true->
 step p(exec p fuel)(mkPackedBody internName first second update)s=Ok(r,final)->
 exists prepared interned returned,
 heap prepared=heap s /\invoke p(exec p fuel)internName[locals s 0;locals s 1]prepared=Ok(returned,interned) /\
 r=Returned[hd(W 0)returned] /\MetadataFrame column(heap interned)(heap final).
Proof.
 intros ReadLookup ReadOnly Safe Body;unfold mkPackedBody in Body;rewrite step_sequence in Body.
 destruct(step p(exec p fuel)mkPackedGuard s)as[[signal mid]|error]eqn:Guard;cbn[bind]in Body;[|discriminate].
 destruct(mk_packed_guard_normal _ _ _ _ _ Guard)as[Signal State];subst signal mid.
 cbn[step]in Body;destruct(evalE(mkPackedCounts first second)s)as[count|error]eqn:Counts;cbn[bind]in Body;[|discriminate].
 set(prepared:=setLoc s 4 count)in *.
 assert(Args:evalArgs[Var 0;Var 1]prepared=Ok[locals s 0;locals s 1])by reflexivity.
 rewrite Args in Body;cbn[bind]in Body.
 destruct(invoke p(exec p fuel)internName[locals s 0;locals s 1]prepared)as[[returned interned]|error]eqn:Intern;
 cbn[bind]in Body;[|discriminate].
 destruct(mk_packed_tail_accepted column readName fd p fuel first second update(setLocs interned[5%nat]returned)r final
 ReadLookup ReadOnly Safe Body)as[Signal Frame].
 exists prepared,interned,returned;split;[reflexivity|];split;[exact Intern|];split;[exact Signal|].
 rewrite setLocs_heap in Frame;exact Frame.
Qed.
Local Transparent invoke exec.
Theorem mk_packed_invoke_accepted column readName fd p fuel name internName first second update s a b values final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb column 5 readName update=true->
 lookup p name=Some(exactMkPacked internName first second update)->
 invoke p(exec p fuel)name[a;b]s=Ok(values,final)->
 locals final=locals s /\exists childFuel prepared interned returned,
 heap prepared=heap s /\invoke p(exec p childFuel)internName[a;b]prepared=Ok(returned,interned) /\
 values=[hd(W 0)returned] /\MetadataFrame column(heap interned)(heap final).
Proof.
 intros ReadLookup ReadOnly Safe Lookup Run;unfold invoke in Run;rewrite Lookup in Run.
 destruct fuel as[|fuel];[discriminate|].
 change((result<-step p(exec p fuel)(mkPackedBody internName first second update)(State(heap s)(localsInit[a;b]));;
 let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 destruct(step p(exec p fuel)(mkPackedBody internName first second update)(State(heap s)(localsInit[a;b])))
 as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 destruct(mk_packed_body_accepted column readName fd p fuel internName first second update(State(heap s)(localsInit[a;b]))signal last
 ReadLookup ReadOnly Safe Body)as[prepared[interned[returned[Prepared[Intern[Signal Frame]]]]]].
 rewrite Signal in Run;injection Run as Values Output;subst values final.
 split;[reflexivity|];exists fuel,prepared,interned,returned.
 split;[exact Prepared|];split;[exact Intern|];split;[reflexivity|exact Frame].
Qed.
End AguaLMkPackedAccepted.
Print Assumptions AguaLMkPackedAccepted.mk_packed_invoke_accepted.
