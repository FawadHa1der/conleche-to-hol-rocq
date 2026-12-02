#!/usr/bin/env python3
"""Retain the primary name-pin meanings already proved by reserved initialization."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_name_views_history_checker import once
from reserved_frontend_ready_checker import TEXT as READY
from reserved_loaded_frontend_checker import TEXT as LOADED
IMPORT='From ConLeche Require Import AguaLRomNamesPins AguaCheckerReservedNameValues.\nImport AguaLRomNamesPins.\n'

def ready_pins():
 text=READY.replace('checker_reserved_frontend_ready','checker_reserved_frontend_ready_pins')
 text=once(text,'(forall array,bytes(heap final)array=bytes(heap s)array).',
  '(forall array,bytes(heap final)array=bytes(heap s)array)/\\NamesPinned(heap final)(W 1)checkerReservedPrimaryNames.')
 return once(text,'split;[rewrite FlagFrame;exact Flag|split;[exact Small70After|split;[exact Small71After|exact Bytes]]].',
  'split;[rewrite FlagFrame;exact Flag|split;[exact Small70After|split;[exact Small71After|split;[exact Bytes|exact(proj1 Meanings)]]]].')

def loaded_pins():
 text=LOADED.replace('checker_reserved_loaded_frontend','checker_reserved_loaded_frontend_pins')
 text=text.replace('AguaCheckerReservedFrontendReady','AguaCheckerReservedFrontendReadyPins').replace('checker_reserved_frontend_ready','checker_reserved_frontend_ready_pins')
 text=once(text,'bytes(heap final)243=input/\\bytes(heap final)244=pins.',
  'bytes(heap final)243=input/\\bytes(heap final)244=pins/\\NamesPinned(heap final)(W 1)checkerReservedPrimaryNames.')
 text=once(text,'Small71After & BytesAfter).','Small71After & BytesAfter & PrimaryPins).')
 return once(text,'split;rewrite BytesAfter,Bytes;reflexivity.',
  'split;[rewrite BytesAfter,Bytes;reflexivity|split;[rewrite BytesAfter,Bytes;reflexivity|exact PrimaryPins]].')

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerReservedFrontendReadyPins',ready_pins()),('AguaCheckerReservedLoadedFrontendPins',loaded_pins())]:
  (a.output/(name+'.v')).write_text(IMPORT+text)
 print('Generated two reserved frontend wrappers retaining primary pin meanings; not compiled.')
if __name__=='__main__':main()
