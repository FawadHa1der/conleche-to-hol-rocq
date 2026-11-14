#!/usr/bin/env python3
"""Specialize complete execution of actual lexical callers."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''(** Constructed finite invocation of the actual literal, scan and field
    callees; all result states and lexical failure values remain exact. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontBoolCode AguaLFrontBoolComplete
 AguaLFrontBinderCode AguaLFrontBinderComplete AguaLFrontSkipCode AguaLFrontSkipComplete
 AguaLFrontNumEndCode AguaLFrontNumEndComplete AguaLFrontSlotNatCode AguaLFrontSlotNatComplete
 AguaLFrontValueAtCode AguaLFrontValueAtComplete AguaLFrontKeyEndCode AguaLFrontKeyEndComplete
 AguaCheckerFrontLiterals AguaCheckerFrontDecimalLeaves AguaCheckerFrontKeyEnd
 AguaCheckerFrontSlotNat AguaCheckerFrontValueAt AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontBoolCode AguaLFrontBoolComplete
 AguaLFrontBinderCode AguaLFrontBinderComplete AguaLFrontSkipCode AguaLFrontSkipComplete
 AguaLFrontNumEndCode AguaLFrontNumEndComplete AguaLFrontSlotNatCode AguaLFrontSlotNatComplete
 AguaLFrontValueAtCode AguaLFrontValueAtComplete AguaLFrontKeyEndCode AguaLFrontKeyEndComplete.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_bool_complete fuel s index:(6<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_bool"[index]s=
 Ok(boolValue(heap s)index,s).
Proof. apply bool_complete with(matchName:="match_lit");[exact checker_scan_bool_lookup|exact checker_match_lit_lookup]. Qed.
Theorem checker_binder_complete fuel s index:(16<fuel)%nat ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_binder_info"[index]s=
 Ok([binderValue(heap s)index],s).
Proof. apply binder_complete with(matchName:="match_word");[exact checker_scan_binder_lookup|exact checker_match_word_lookup]. Qed.
Theorem checker_skip_ws_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"skip_ws"[index]s=
 Ok([skipValue(heap s)whitespaceClasses index],s).
Proof. apply skip_complete;exact checker_skip_ws_lookup. Qed.
Theorem checker_skip_digits_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"skip_digits"[index]s=
 Ok([skipValue(heap s)decimalClasses index],s).
Proof. apply skip_complete;exact checker_skip_digits_lookup. Qed.
Theorem checker_key_end_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"key_end"[index]s=
 Ok([keyEndValue(heap s)index],s).
Proof. apply key_end_complete;exact checker_key_end_lookup. Qed.
Theorem checker_num_end_complete fuel s index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"num_end"[index]s=
 Ok([numEndValue(heap s)index],s).
Proof. apply num_end_complete with(digitsName:="skip_digits");[exact checker_num_end_lookup|exact checker_skip_digits_lookup]. Qed.
Theorem checker_slot_nat_complete fuel s key index:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S fuel))))
 "slot_nat"[key;index]s=Ok([slotNatValue(heap s)key index],s).
Proof. apply slot_nat_complete with(numName:="num_end")(digitsName:="skip_digits");
 [exact checker_slot_nat_lookup|exact checker_num_end_lookup|exact checker_skip_digits_lookup]. Qed.
Theorem checker_value_at_complete fuel s index ending:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))
 "value_at"[index;ending]s=Ok([valueAtValue(heap s)index ending],s).
Proof. apply value_at_complete with(skipName:="skip_ws");[exact checker_value_at_lookup|exact checker_skip_ws_lookup]. Qed.
Print Assumptions checker_value_at_complete.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned staged source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerFrontLexicalCompletion.v').write_text(TEXT)
    print('Generated complete actual lexical caller execution.')


if __name__ == '__main__':
    main()
