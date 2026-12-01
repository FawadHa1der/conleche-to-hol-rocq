(** A successful call to the literal ROM name function exposes its checked
    tag read and exact continuation at one smaller interpreter fuel. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLRomNameCode.
Import ListNotations X64Words AguaL AguaLStage AguaLRomNameCode.
Unset Implicit Arguments.
Module AguaLRomNameEntry.
Definition romNameEntered s start tag:=setLoc(State(heap s)(localsInit[start]))1 tag.
Local Opaque romNameTail U W.
Theorem rom_name_entry p self anon wordReader put stringIntern numberIntern fuel s start values final:
 lookup p self=Some(exactRomName self anon wordReader put stringIntern numberIntern)->
 invoke p(exec p fuel)self[start]s=Ok(values,final)->
 exists k tag signal last,fuel=Datatypes.S k/\ld8(heap s)244 start=Ok tag/\
 step p(exec p k)(romNameTail self anon wordReader put stringIntern numberIntern)(romNameEntered s start tag)=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactRomName self anon wordReader put stringIntern numberIntern)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|k];[discriminate|].
 change(step p(exec p k)(romNameBody self anon wordReader put stringIntern numberIntern)(State(heap s)(localsInit[start]))=Ok(signal,last))in Body.
 cbn[romNameBody step evalE bind heap locals localsInit nth]in Body.
 match type of Body with context[ld8 ?memory ?array ?index]=>destruct(ld8 memory array index)as[tag|error]eqn:Read end;
 cbn[bind]in Body;[|discriminate].
 exists k,tag,signal,last;split;[reflexivity|split;[reflexivity|split;[exact Body|exact(conj Values Final)]]].
Qed.
End AguaLRomNameEntry.
Print Assumptions AguaLRomNameEntry.rom_name_entry.
