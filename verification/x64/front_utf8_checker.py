#!/usr/bin/env python3
"""Specialize the proved UTF-8 emitter to the pinned actual checker function."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** The actual pinned utf8_put function, independently compared with
    the exact source syntax, has the proved word model and write footprint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontUtf8Code AguaLFrontUtf8Model
  AguaLFrontUtf8Execution AguaLFrontUtf8Frame AguaCheckerSourcePart052 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontUtf8Code AguaLFrontUtf8Model
  AguaLFrontUtf8Execution AguaLFrontUtf8Frame.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_utf8_put_definition : AguaCheckerSourceFn1666=exactUtf8Put.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_utf8_put_lookup : lookup AguaCheckerSourceProgram "utf8_put"=Some exactUtf8Put.
Proof. rewrite <-checker_utf8_put_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_utf8_put fuel state top count cp values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "utf8_put" [top;count;cp] state=Ok(values,final) ->
  locals final=locals state /\ exists advanced,values=[advanced] /\
    utf8PutModel (heap state) top count cp=Some(advanced,heap final).
Proof.
  apply utf8_put_invoke;exact checker_utf8_put_lookup.
Qed.
Theorem checker_utf8_put_frame fuel state top count cp values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "utf8_put" [top;count;cp] state=Ok(values,final) ->
  bytes(heap final)=bytes(heap state) /\ globals(heap final)=globals(heap state) /\
  (forall a,List.length(words(heap final) a)=List.length(words(heap state) a)) /\
  (forall a,arr a<>0%nat -> words(heap final) a=words(heap state) a).
Proof.
  intro Run;destruct(checker_utf8_put fuel state top count cp values final Run) as [_ [advanced [_ Model]]].
  exact(utf8_put_model_frame (heap state) top count cp advanced (heap final) Model).
Qed.
Print Assumptions checker_utf8_put.
Print Assumptions checker_utf8_put_frame.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontUtf8.v').write_text(TEXT)
    print('Generated actual UTF-8 emitter refinement and memory frame.')

if __name__ == '__main__':
    main()
