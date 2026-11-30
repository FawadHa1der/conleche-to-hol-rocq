#!/usr/bin/env python3
"""Connect each actual vi_rec_idx comparison to the source index predicate."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaExprObservation AguaLFrontNameMeaning
 AguaLFrontPersistentNameEquality AguaLFrontIdGet AguaLFrontDeclRowMeaning AguaLInductivePiSort
 AguaLFrontInductiveRecIndexCode AguaLFrontInductiveRecIndexSource
 AguaCheckerInductivePiSort AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaExprObservation AguaLFrontNameMeaning
 AguaLFrontPersistentNameEquality AguaLFrontIdGet AguaLFrontDeclRowMeaning AguaLInductivePiSort
 AguaLFrontInductiveRecIndexCode AguaLFrontInductiveRecIndexSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rec_index_definition:AguaCheckerSourceFn@REC@=exactViRecIndex.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_rec_index_lookup:lookup AguaCheckerSourceProgram "vi_rec_idx"=Some exactViRecIndex.
Proof. rewrite <-checker_inductive_rec_index_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb ld64.
Theorem checker_inductive_rec_index_test names levels graph fuel s owner name value params indices signal final:
 NameStores names(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 FrontNameMeaning(heap s)(locals s 0)owner->
 FrontNameMeaning(heap s)(readWord(heap s)(tier0 71)(add(locals s 4)(locals s 7)))name->
 FullExpressionReadback levels(heap s)(readWord(heap s)(tier0 71)(add(locals s 5)(locals s 7)))value->
 locals s 1=W(Z.of_nat indices)->locals s 2=W(Z.of_nat params)->
 Z.of_nat params<1000000000000000000->Z.of_nat indices<1000000000000000000->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecIndexTest s=Ok(signal,final)->
 signal=Normal/\heap final=heap s/\(forall j,(j<8)%nat->locals final j=locals s j)/\
 TypeIndexCheck owner params indices name value.
Proof.
 intros Stores Closed Observed Owner Name Value IndicesWord ParamsWord ParamsBound IndicesBound Run.
 unfold viRecIndexTest in Run;cbn[step evalC evalCmp evalE evalBin evalArgs bind]in Run.
 destruct(ld64(heap s)(tier0 71)(add(locals s 4)(locals s 7)))as[handle|error]eqn:NameRead;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ NameRead)as Handle.
 pose proof(comparison names(heap s)(readWord(heap s)(tier0 71)(add(locals s 4)(locals s 7)))(locals s 0)name owner Stores Closed Name Owner)as Compare.
 rewrite <-Handle,Compare in Run.
 destruct(Syntax.Name_eqb name owner)eqn:Equal;cbn[bind]in Run.
 - destruct(ld64(heap s)(tier0 71)(add(locals s 5)(locals s 7)))as[typeHandle|error]eqn:TypeRead;cbn[bind]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ TypeRead)as TypeHandle;rewrite TypeHandle in Value.
   destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pi_sort_tele_len"[locals s 6;typeHandle]s)
    as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
   destruct(checker_inductive_pi_sort_readback fuel levels graph s(locals s 6)typeHandle value values after Observed Value Call)
    as[After[Values Depth]].
   subst after values;destruct(ExportC.piSortTeleLen value)as[count|]eqn:Sort;
    cbn[sortTeleReply setLocs setLoc locals heap Nat.eqb hd tl]in Run.
   + change(eqb(W 1)(W 0))with false in Run;cbn[bind]in Run.
     rewrite IndicesWord,ParamsWord in Run.
     destruct(eqb(add(W(Z.of_nat params))(W(Z.of_nat indices)))(W(Z.of_nat count)))eqn:Count;cbn[bind]in Run;[|discriminate].
     injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|split]].
     * intros j Bound;cbn[setLocs setLoc locals hd tl].
       assert((j=?9)%nat=false)by(apply Nat.eqb_neq;lia);assert((j=?8)%nat=false)by(apply Nat.eqb_neq;lia);now rewrite H,H0.
     * intros actual Match Source;rewrite Sort in Source;injection Source as Same;subst actual.
       apply bounded_sum_exact;[exact ParamsBound|exact IndicesBound| |exact Count].
       rewrite <- (source_sort_depth value count Sort)in Depth;pose proof(U_range(locals s 6));lia.
   + rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
     injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|split]].
     * intros j Bound;cbn[setLocs setLoc locals hd tl].
       assert((j=?9)%nat=false)by(apply Nat.eqb_neq;lia);assert((j=?8)%nat=false)by(apply Nat.eqb_neq;lia);now rewrite H,H0.
     * intros count Match Source;rewrite Sort in Source;discriminate.
 - injection Run as Signal Final;subst signal final;repeat split;auto.
   intros count Match Source;rewrite Equal in Match;discriminate.
Qed.
Print Assumptions checker_inductive_rec_index_test.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_rec_idx')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecIndexTest.v').write_text(text)
 print('Generated actual recursor index comparison and source predicate proof.')
if __name__=='__main__':main()
