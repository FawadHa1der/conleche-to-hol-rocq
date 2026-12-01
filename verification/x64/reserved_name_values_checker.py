#!/usr/bin/env python3
"""Kernel-check the exact names decoded from the pinned reserved-name ROM prefix."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,bytes_literal
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,_=read_program(source);rom=data[6]
 def name_at(at):
  tag=rom[at];at+=1
  if tag==0:return 'Syntax.NAnon',at
  parent,at=name_at(at);payload=int.from_bytes(rom[at:at+8],'little');at+=8
  if tag==1:
   text='['+';'.join(str(x)+'%nat'for x in rom[at:at+payload])+']'
   return '(Syntax.NStr '+parent+' '+text+')',at+payload
  if tag==2:return '(Syntax.NNum '+parent+' '+str(payload)+'%nat)',at
  raise ValueError('unknown name tag')
 first=[];second=[];at=0
 for _ in range(51):n,at=name_at(at);first.append(n)
 middle=at
 for _ in range(16):n,at=name_at(at);second.append(n)
 if middle!=1245 or at!=1600:raise ValueError('reserved name ranges changed')
 text=f'''From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLRomNameModel AguaLRomNamesModel AguaLRomNameChecked AguaCheckerPinStage.
Import ListNotations X64Words AguaL AguaLRomNameModel AguaLRomNamesModel AguaLRomNameChecked.
Unset Implicit Arguments.
Definition checkerReservedNameBytes:list byte:={bytes_literal(rom[:at])}.
Definition checkerReservedPrimaryNames:list Syntax.Name:=[{';'.join(first)}].
Definition checkerReservedInductiveNames:list Syntax.Name:=[{';'.join(second)}].
Theorem checker_reserved_name_bytes:firstn 1600 checkerPinROM=checkerReservedNameBytes.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_reserved_primary_decode:
 romCheckedNames 55 checkerReservedNameBytes(W 0)(W 51)=Some(checkerReservedPrimaryNames,W 1245).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_reserved_inductive_decode:
 romCheckedNames 20 checkerReservedNameBytes(W 1245)(W 16)=Some(checkerReservedInductiveNames,W 1600).
Proof. vm_compute;reflexivity. Qed.
Local Opaque checkerPinROM checkerReservedNameBytes checkerReservedPrimaryNames checkerReservedInductiveNames romNamesDecode.
Theorem checker_reserved_name_prefix input:
 input=checkerPinROM++skipn(List.length checkerPinROM)input->
 exists tail,input=checkerReservedNameBytes++tail.
Proof.
 intro Prefix;exists(skipn 1600 checkerPinROM++skipn(List.length checkerPinROM)input).
 rewrite<-checker_reserved_name_bytes,app_assoc,firstn_skipn;exact Prefix.
Qed.
Theorem checker_reserved_primary_identify input tail fuel decoded ending:
 input=checkerReservedNameBytes++tail->romNamesDecode fuel input(W 0)(W 51)=Some(decoded,ending)->
 decoded=checkerReservedPrimaryNames/\\ending=W 1245.
Proof.
 intros Input Decode;subst input.
 pose proof(rom_checked_names_identify 55 checkerReservedNameBytes(W 0)(W 51)(checkerReservedPrimaryNames,W 1245)tail fuel(decoded,ending)
 checker_reserved_primary_decode Decode)as Same;injection Same;auto.
Qed.
Theorem checker_reserved_inductive_identify input tail fuel decoded ending:
 input=checkerReservedNameBytes++tail->romNamesDecode fuel input(W 1245)(W 16)=Some(decoded,ending)->
 decoded=checkerReservedInductiveNames/\\ending=W 1600.
Proof.
 intros Input Decode;subst input.
 pose proof(rom_checked_names_identify 20 checkerReservedNameBytes(W 1245)(W 16)(checkerReservedInductiveNames,W 1600)tail fuel(decoded,ending)
 checker_reserved_inductive_decode Decode)as Same;injection Same;auto.
Qed.
Print Assumptions checker_reserved_primary_identify.
Print Assumptions checker_reserved_inductive_identify.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNameValues.v').write_text(text)
 print('Generated kernel-checked67reservedname values from1600actual ROMbytes.')
if __name__=='__main__':main()
