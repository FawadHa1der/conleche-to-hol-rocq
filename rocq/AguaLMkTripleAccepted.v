(** Exact three-argument wrapper skeleton used by mk_let and mk_proj.
    A checked read-only prefix derives its real intern call, and a checked
    metadata tail preserves the returned local and all other arrays. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly
 AguaLMetadataFrame AguaLMetadataEffects AguaLMkPackedCode AguaLReadOnlyCallPrefix.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly
 AguaLMetadataFrame AguaLMetadataEffects AguaLMkPackedCode AguaLReadOnlyCallPrefix.
Unset Implicit Arguments.
Module AguaLMkTripleAccepted.
Definition mkTripleTail keep update:=Seq update(Return[Var keep]).
Definition mkTripleBody prefix internName keep update:=prefixChain prefix
 (Seq(Call[keep]internName[Var 0;Var 1;Var 2])(mkTripleTail keep update)).
Definition exactMkTriple total prefix internName keep update:=FunDecl 3 total(mkTripleBody prefix internName keep update).
Local Opaque U W invoke exec.
Theorem mk_triple_tail_accepted column keep readName fd p fuel update s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb column keep readName update=true->
 step p(exec p fuel)(mkTripleTail keep update)s=Ok(r,final)->
 r=Returned[locals s keep] /\MetadataFrame column(heap s)(heap final).
Proof.
 intros Lookup ReadOnly Safe Run;unfold mkTripleTail in Run;rewrite step_sequence in Run.
 destruct(step p(exec p fuel)update s)as[[signal mid]|error]eqn:Updated;cbn[bind]in Run;[|discriminate].
 destruct(metadata_step_frame column keep readName fd p fuel update s signal mid Lookup ReadOnly Safe Updated)as[Signal[Keep Frame]];subst signal.
 cbn[step evalArgs evalE bind]in Run;injection Run as Signal State;subst r final;rewrite Keep;split;[reflexivity|exact Frame].
Qed.
Theorem mk_triple_body_accepted column keep readName fd p fuel prefix internName update s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->
 forallb(readPrefixSafeb[0%nat;1%nat;2%nat]readName)prefix=true->metadataSafeb column keep readName update=true->
 step p(exec p fuel)(mkTripleBody prefix internName keep update)s=Ok(r,final)->
 exists prepared interned returned,heap prepared=heap s /\
 invoke p(exec p fuel)internName[locals s 0;locals s 1;locals s 2]prepared=Ok(returned,interned) /\
 r=Returned[hd(W 0)returned] /\MetadataFrame column(heap interned)(heap final).
Proof.
 intros Lookup ReadOnly Prefix Safe Body;unfold mkTripleBody in Body.
 destruct(read_prefix_chain[0%nat;1%nat;2%nat]readName fd p fuel prefix _ s r final Lookup ReadOnly Prefix Body)
 as[prepared[Prepared[Keep Run]]].
 cbn[step evalArgs evalE bind]in Run.
 rewrite !Keep in Run by (cbn;auto).
 destruct(invoke p(exec p fuel)internName[locals s 0;locals s 1;locals s 2]prepared)
 as[[returned interned]|error]eqn:Intern;cbn[bind]in Run;[|discriminate].
 destruct(mk_triple_tail_accepted column keep readName fd p fuel update(setLocs interned[keep]returned)r final
 Lookup ReadOnly Safe Run)as[Signal Frame].
 exists prepared,interned,returned;split;[exact Prepared|];split;[exact Intern|];split.
 - cbn[setLocs]in Signal;rewrite setLoc_here in Signal;exact Signal.
 - rewrite setLocs_heap in Frame;exact Frame.
Qed.
Local Transparent invoke exec.
Theorem mk_triple_invoke_accepted column total keep readName fd p fuel name prefix internName update s a b c values final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->
 forallb(readPrefixSafeb[0%nat;1%nat;2%nat]readName)prefix=true->metadataSafeb column keep readName update=true->
 lookup p name=Some(exactMkTriple total prefix internName keep update)->
 invoke p(exec p fuel)name[a;b;c]s=Ok(values,final)->
 locals final=locals s /\exists childFuel prepared interned returned,
 heap prepared=heap s /\invoke p(exec p childFuel)internName[a;b;c]prepared=Ok(returned,interned) /\
 values=[hd(W 0)returned] /\MetadataFrame column(heap interned)(heap final).
Proof.
 intros ReadLookup ReadOnly Prefix Safe Lookup Run;unfold invoke in Run;rewrite Lookup in Run.
 destruct fuel as[|fuel];[discriminate|].
 change((result<-step p(exec p fuel)(mkTripleBody prefix internName keep update)(State(heap s)(localsInit[a;b;c]));;
 let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 destruct(step p(exec p fuel)(mkTripleBody prefix internName keep update)(State(heap s)(localsInit[a;b;c])))
 as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 destruct(mk_triple_body_accepted column keep readName fd p fuel prefix internName update(State(heap s)(localsInit[a;b;c]))signal last
 ReadLookup ReadOnly Prefix Safe Body)as[prepared[interned[returned[Prepared[Intern[Signal Frame]]]]]].
 rewrite Signal in Run;injection Run as Values Output;subst values final.
 split;[reflexivity|];exists fuel,prepared,interned,returned.
 split;[exact Prepared|];split;[exact Intern|];split;[reflexivity|exact Frame].
Qed.
End AguaLMkTripleAccepted.
Print Assumptions AguaLMkTripleAccepted.mk_triple_invoke_accepted.
