#!/usr/bin/env python3
"""Complete the fuel induction for original recursive ROM-name source semantics."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLStage
 AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontNameMeaning
 AguaLRomNameCode AguaLRomNameEntry AguaLRomNamePrepared AguaLRomNameModel AguaLRomNameControl
 AguaCheckerSourceProgram AguaCheckerRomNameDefinition AguaCheckerByteFrame
 AguaCheckerRomNameAnonSource AguaCheckerRomNameRecursivePrefix AguaCheckerRomNameNumberDispatch AguaCheckerRomNameStringDispatch.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLRomNameCode AguaLRomNameEntry AguaLRomNamePrepared AguaLRomNameModel AguaLRomNameControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add romNameDecode.
Theorem checker_rom_name_source fuel:forall names levels lists graph persistent scratch s start values final handles nameHandles levelHandles st,
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rom_name"[start]s=Ok(values,final)->
 exists value names' name next,values=[value;next]/\U value<4294967296/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap final)value name/\romNameDecode fuel(bytes(heap s)244)start=Some(name,next).
Proof.
 induction fuel as[|fuel IH];intros names levels lists graph persistent scratch s start values final handles nameHandles levelHandles st Before Run.
 - destruct(rom_name_entry AguaCheckerSourceProgram "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 0 s start values final checker_rom_name_lookup Run)as[k[tag[signal[last[Fuel Rest]]]]];discriminate.
 - destruct(rom_name_entry AguaCheckerSourceProgram "rom_name" "intern_nanon" "rom_u64" "rom_put" "intern_nstr" "intern_nnum"
 (Datatypes.S fuel)s start values final checker_rom_name_lookup Run)as[k[tag[signal[last[Fuel[Read[Tail[Values Final]]]]]]]].
 injection Fuel as Equal;subst k.
 destruct(rom_byte_checked(heap s)start tag Read)as[byte[Byte TagWord]].
 clear Tail Values Final signal last.
 destruct(eqb tag(W 0))eqn:Anon.
 + apply eqb_spec in Anon.
   destruct(checker_rom_name_anon_source names levels lists graph persistent scratch(Datatypes.S fuel)s start values final
   handles nameHandles levelHandles st Before ltac:(rewrite <-Anon;exact Read)Run)as[value[names'[Returned[Bound[Views[After Meaning]]]]]].
   exists value,names',Syntax.NAnon,(add start(W 1));split;[exact Returned|split;[exact Bound|split;[exact Views|split;[exact After|split;[exact Meaning|]]]]].
   cbn[romNameDecode];rewrite Byte,<-TagWord,Anon,eqb_refl;reflexivity.
 + destruct(checker_rom_name_recursive_prefix(Datatypes.S fuel)s start tag values final Read Anon Run)
   as[k[childValues[childAfter[payload[childSignal[childLast[Fuel'[Child[Locals[Word[Dispatch[Output Endpoint]]]]]]]]]]]].
   injection Fuel' as Equal;subst k.
   destruct(IH names levels lists graph persistent scratch(romNameEntered s start tag)(add start(W 1))childValues childAfter
   handles nameHandles levelHandles st Before Child)
   as[pre[childNames[parent[next[ChildValues[ChildBound[ChildViews[ChildState[Parent DecodedChild]]]]]]]]].
   subst childValues.
   pose proof(@checker_source_byte_frame fuel "rom_name"[add start(W 1)](romNameEntered s start tag)[pre;next]childAfter Child 244%nat)as Bytes.
   change(bytes(heap childAfter)244=bytes(heap s)244)in Bytes.
   pose proof(rom_word_checked(heap childAfter)next payload Word)as WordMeaning;rewrite Bytes in WordMeaning.
   change(romNameDecode fuel(bytes(heap s)244)(add start(W 1))=Some(parent,next))in DecodedChild.
   destruct(eqb tag(W 1))eqn:String.
   * destruct(checker_rom_name_string_dispatch childNames levels lists graph persistent scratch fuel childAfter pre next payload s start tag
     childSignal childLast handles nameHandles levelHandles st parent ChildState Parent Locals String Dispatch)
     as[value[names'[Signal[Bound[Views[After Meaning]]]]]].
     rewrite Bytes in Meaning;subst childSignal final;cbn[retVal]in Output.
     exists value,names',(Syntax.NStr parent(romNameBytes(bytes(heap s)244)(add next(W 8))payload)),(add(add next(W 8))payload).
     split;[exact Output|split;[exact Bound|split;[intros h node Old;apply Views,ChildViews;exact Old|split;[exact After|split;[exact Meaning|]]]]].
     cbn[romNameDecode];rewrite Byte,<-TagWord,Anon,DecodedChild,WordMeaning,String;reflexivity.
   * assert(PreparedTag:locals(romNamePrepared childAfter[pre;next]payload)1=tag)by(eapply rom_name_prepared_tag;exact Locals).
     pose proof(rom_name_dispatch_tag AguaCheckerSourceProgram fuel "rom_put" "intern_nstr" "intern_nnum"
     (romNamePrepared childAfter[pre;next]payload)childSignal childLast ltac:(rewrite PreparedTag;exact String)Dispatch)as Number.
     rewrite PreparedTag in Number.
     destruct(checker_rom_name_number_dispatch childNames levels lists graph persistent scratch fuel childAfter pre next payload s start tag
     childSignal childLast handles nameHandles levelHandles st parent ChildState Parent Locals String Number Dispatch)
     as[value[names'[Signal[Bound[Views[After Meaning]]]]]].
     subst childSignal final;cbn[retVal]in Output.
     exists value,names',(Syntax.NNum parent(Z.to_nat(U payload))),(add next(W 8)).
     split;[exact Output|split;[exact Bound|split;[intros h node Old;apply Views,ChildViews;exact Old|split;[exact After|split;[exact Meaning|]]]]].
     cbn[romNameDecode];rewrite Byte,<-TagWord,Anon,DecodedChild,WordMeaning,String,Number;reflexivity.
Qed.
Print Assumptions checker_rom_name_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerRomNameSource.v').write_text(TEXT)
 print('Generated complete original recursive ROM-name source refinement.')
if __name__=='__main__':main()
