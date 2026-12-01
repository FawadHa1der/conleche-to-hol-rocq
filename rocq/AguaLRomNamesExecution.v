(** Successful original pin traversal exposes the real name call, checked
    vector write, and smaller-fuel recursive traversal in their exact order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLRomNameCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLRomNameCode.
Unset Implicit Arguments.
Module AguaLRomNamesExecution.
Definition romNamesAfterName s values:=setLocs s[3%nat;0%nat]values.
Definition romNamesAfterStore s:=setHeap s(set64(heap s)(tier0 128)(locals s 2)(locals s 3)).
Local Opaque U W add sub invoke setLocs set64.
Theorem rom_names_entry p self nameReader fuel s start count base values final:
 lookup p self=Some(exactRomNames self nameReader)->
 invoke p(exec p fuel)self[start;count;base]s=Ok(values,final)->
 exists k signal last,fuel=Datatypes.S k/\
 step p(exec p k)(romNamesBody self nameReader)(State(heap s)(localsInit[start;count;base]))=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactRomNames self nameReader)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|k];[discriminate|].
 exists k,signal,last;exact(conj eq_refl(conj Body(conj Values Final))).
Qed.
Theorem rom_names_empty p fuel self nameReader s:
 eqb(locals s 1)(W 0)=true->
 step p(exec p fuel)(romNamesBody self nameReader)s=Ok(Returned[locals s 0],s).
Proof.
 intro Empty;cbn[romNamesBody step evalC evalE evalCmp evalArgs bind];rewrite Empty;reflexivity.
Qed.
Theorem rom_names_nonempty p fuel self nameReader s signal final:
 eqb(locals s 1)(W 0)=false->
 step p(exec p fuel)(romNamesBody self nameReader)s=Ok(signal,final)->
 exists nameValues nameAfter returned after,
 invoke p(exec p fuel)nameReader[locals s 0]s=Ok(nameValues,nameAfter)/\
 bound(locals(romNamesAfterName nameAfter nameValues)2)
   (words(heap(romNamesAfterName nameAfter nameValues))(tier0 128))=true/\
 invoke p(exec p fuel)self
   [locals(romNamesAfterName nameAfter nameValues)0;
    sub(locals(romNamesAfterName nameAfter nameValues)1)(W 1);
    add(locals(romNamesAfterName nameAfter nameValues)2)(W 1)]
   (romNamesAfterStore(romNamesAfterName nameAfter nameValues))=Ok(returned,after)/\
 signal=Returned[hd(W 0)returned]/\final=setLocs after[4%nat]returned.
Proof.
 intros Nonempty Run;cbn[romNamesBody step evalC evalE evalCmp evalArgs evalBin bind]in Run;rewrite Nonempty in Run;cbn[bind step evalE evalArgs evalBin]in Run.
 destruct(invoke p(exec p fuel)nameReader[locals s 0]s)as[[nameValues nameAfter]|error]eqn:Name;
 cbn[bind]in Run;[|discriminate].
 fold(romNamesAfterName nameAfter nameValues)in Run.
 destruct(bound(locals(romNamesAfterName nameAfter nameValues)2)
 (words(heap(romNamesAfterName nameAfter nameValues))(tier0 128)))eqn:Room;
 cbn[bind]in Run;[|discriminate].
 fold(romNamesAfterStore(romNamesAfterName nameAfter nameValues))in Run.
 assert(StoreLocals:locals(romNamesAfterStore(romNamesAfterName nameAfter nameValues))=locals(romNamesAfterName nameAfter nameValues))by reflexivity.
 rewrite StoreLocals in Run.
 destruct(invoke p(exec p fuel)self
 [locals(romNamesAfterName nameAfter nameValues)0;
 sub(locals(romNamesAfterName nameAfter nameValues)1)(W 1);
 add(locals(romNamesAfterName nameAfter nameValues)2)(W 1)]
 (romNamesAfterStore(romNamesAfterName nameAfter nameValues)))as[[returned after]|error]eqn:Rest;
 cbn[bind setLocs setLoc locals Nat.eqb hd tl]in Run;[|discriminate].
 injection Run as Signal Final;exists nameValues,nameAfter,returned,after;
 split;[reflexivity|split;[exact Room|split;[exact Rest|split;[symmetry;exact Signal|symmetry;exact Final]]]].
Qed.
End AguaLRomNamesExecution.
Print Assumptions AguaLRomNamesExecution.rom_names_nonempty.
