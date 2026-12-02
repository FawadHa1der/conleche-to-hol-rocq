#!/usr/bin/env python3
"""Transport canonical reserved-name meanings through both actual name allocators."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    cases = [
        ('nat_op_names', 'AguaCheckerNatOpNames', 'checker_nat_op_names', 'natOpNames', 14,
         ['natPredName', 'natAddName', 'natSubName', 'natMulName', 'natPowName', 'natBeqName', 'natBleName']),
        ('nat_div_mod_names', 'AguaCheckerNatDivModNames', 'checker_nat_div_mod_names', 'natDivModNames', 21,
         ['natDivName', 'natModName', 'natGcdName', 'natLandName', 'natLorName', 'natXorName', 'natShiftLeftName', 'natShiftRightName']),
    ]
    for function_name, module, theorem, names, first, members in cases:
        amount = len(members)
        proof = '\n'.join(
            f' constructor;[exact(AguaLRomNamesAt.at_position m(W 1)checkerReservedPrimaryNames {first+i}%nat {name} Pins ltac:(vm_compute;reflexivity))|].'
            for i, name in enumerate(members))
        text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax CoreNative X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLPinVectorWrites AguaLAllocatedPinVector AguaLIwAlloc
 AguaLRomNamesAt AguaLRomNamesPins AguaLHoistFrame AguaLHoistNamesFrame AguaLHoistPinNamesFrame
 AguaCheckerReservedNameValues {module} AguaCheckerSourceProgram.
Import ListNotations CoreNative X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLRomNamesPins AguaLHoistFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem {theorem}_meanings m:
 NamesPinned m(W 1)checkerReservedPrimaryNames->
 Forall2(FrontNameMeaning m)({theorem}_values m){names}.
Proof.
 intro Pins;unfold {theorem}_values,{names}.
{proof}
 constructor.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem {theorem}_named graph fuel s values final:
 NameStores graph(heap s)->NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{function_name}"[]s=Ok(values,final)->
 exists base,values=[base;W {amount}]/\\locals final=locals s/\\NamedVector(heap final)base {names}/\\
 HoistFrame(heap s)(heap final)/\\NameStores graph(heap final)/\\
 NamesPinned(heap final)(W 1)checkerReservedPrimaryNames/\\
 base=readWord(heap s)(tier0 1)(W 200)/\\U base+{amount}<wordModulus/\\
 readWord(heap final)(tier0 1)(W 200)=add base(W {amount})/\\
 (forall address,U address<U base->readWord(heap final)(tier0 200)address=readWord(heap s)(tier0 200)address).
Proof.
 intros Stores Pins Run.
 destruct({theorem}_execution fuel s values final Run)
  as(base & Values & Locals & Base & Capacity & Room & Header & Written).
 assert(Count:U(W {amount})=Z.of_nat(List.length({theorem}_values(heap s))))by(vm_compute;reflexivity).
 assert(NoWrap:U base+U(W {amount})<wordModulus).
 {{ change(U base+{amount}<wordModulus);exact Room. }}
 pose proof(AguaLAllocatedPinVector.frame(heap s)base(W {amount})({theorem}_values(heap s))(heap final)Written)as Frame.
 assert(Reserved:words(heap final)(tier0 128)=words(heap s)(tier0 128)).
 {{ rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 128)Written ltac:(discriminate)).
   unfold AguaLIwAlloc.iwAllocMemory;apply words_set64_other;discriminate. }}
 exists base;split;[exact Values|split;[exact Locals|split]].
 - exact(AguaLAllocatedPinVector.named graph(heap s)base(W {amount})({theorem}_values(heap s)){names}(heap final)
    Stores({theorem}_meanings(heap s)Pins)Written Count NoWrap).
 - split;[exact Frame|split;[exact(AguaLHoistNamesFrame.stores graph(heap s)(heap final)Frame Stores)|split]].
   + exact(AguaLHoistPinNamesFrame.ordered graph(heap s)(heap final)(W 1)checkerReservedPrimaryNames Stores Frame Reserved Pins).
   + split;[exact Base|split;[exact Room|split]].
     * exact(AguaLAllocatedPinVector.frontier(heap s)base(W {amount})({theorem}_values(heap s))(heap final)Written Header).
     * intros address Below;exact(AguaLAllocatedPinVector.prefix(heap s)base(W {amount})({theorem}_values(heap s))
        (heap final)address Written Count NoWrap Below).
Qed.
Print Assumptions {theorem}_named.
'''
        (args.output / (module + 'Named.v')).write_text(text)
    print('Generated two source-name allocator meaning wrappers; no proof compiler invoked.')


if __name__ == '__main__':
    main()
