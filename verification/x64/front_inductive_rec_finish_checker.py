#!/usr/bin/env python3
"""Connect original vi_rec name-prefix and index-loop calls to source recursor index validation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaExprObservation AguaLFrontNameMeaning AguaLFrontIdGet
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveRecCheckCode AguaLFrontInductiveRecSource AguaLNameRecPrefix
 AguaCheckerSourceProgram AguaCheckerNameRecPrefix AguaCheckerFrontInductiveRecIndex.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaExprObservation AguaLFrontNameMeaning AguaLFrontIdGet
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveRecCheckCode AguaLFrontInductiveRecSource AguaLNameRecPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb ld64.
Theorem checker_inductive_rec_finish names levels graph fuel s pointer record rn nameHandle params budget nameBase typeBase typeNames types signal final:
 NameStores names(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 RecStored(heap s)pointer record->RecLimits record->FrontNameMeaning(heap s)nameHandle rn->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)typeBase types->List.length typeNames=List.length types->
 Z.of_nat(List.length typeNames)<wordModulus->Z.of_nat params<1000000000000000000->
 locals s 0=pointer->locals s 1=W(Z.of_nat params)->locals s 2=W(Z.of_nat(List.length typeNames))->
 locals s 5=nameBase->locals s 6=typeBase->locals s 7=budget->locals s 8=nameHandle->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecFinish s=Ok(signal,final)->
 heap final=heap s/\signal=Returned[W 0]/\SourceRecIndices rn params(recNumIndices record)typeNames types.
Proof.
 intros Stores Closed Observed Stored Limits Name Names Types Length CountBound ParamsBound Pointer ParamsWord CountWord NameBase TypeBase Budget NameWord Run.
 unfold viRecFinish in Run;cbn[step evalC evalCmp evalE evalBin evalArgs bind]in Run;rewrite NameWord in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_rec_pre"[nameHandle]s)
  as[[values after]|error]eqn:Prefix;cbn[bind]in Run;[|discriminate].
 destruct(checker_name_rec_prefix fuel s nameHandle rn values after Name Prefix)as[After Result];subst after.
 destruct rn as[|owner component|owner number];cbn[NameRecResult]in Result.
 - subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;rewrite X64Words.eqb_refl in Run;cbn[negb bind]in Run.
   injection Run as Signal Final;subst signal final;repeat split.
 - destruct(Syntax.NameComponent_eqb component[114%nat;101%nat;99%nat])eqn:Match.
   + destruct Result as[parent[Values Parent]];subst values.
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;change(eqb(W 1)(W 0))with false in Run;cbn[negb bind]in Run.
     rewrite Pointer,ParamsWord,CountWord,NameBase,TypeBase,Budget in Run.
     destruct(ld64(heap s)(tier0 70)(add pointer(W 5)))as[indexWord|error]eqn:IndexRead;cbn[bind]in Run;[|discriminate].
     pose proof(Stored 5%nat ltac:(lia))as[IndexCell IndexFit];cbn[RecFieldStored recFieldValue recFieldOffset]in IndexCell,IndexFit.
     change(readWord(heap s)(tier0 70)(add pointer(W 5))=W(Z.of_nat(recNumIndices record)))in IndexCell.
     pose proof(front_id_ld64 _ _ _ _ IndexRead)as Index;rewrite IndexCell in Index;subst indexWord.
     match type of Run with context[invoke ?program ?continuation "vi_rec_idx" ?args ?state]=>
      destruct(invoke program continuation "vi_rec_idx" args state)as[[values after]|error]eqn:Call
     end;cbn[bind]in Run;[|discriminate].
     destruct(checker_inductive_rec_indices_source names levels graph fuel(setLocs s[9%nat;10%nat][W 1;parent])
      (Syntax.NStr owner component)parent owner params(recNumIndices record)nameBase typeBase budget typeNames types values after
      Stores Closed Observed Parent Names Types Length CountBound ParamsBound(Limits 5%nat ltac:(lia))Call)
      as[After[Values Checked]];subst after values.
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;injection Run as Signal Final;subst signal final.
     split;[reflexivity|split;[reflexivity|]].
     unfold SourceRecIndices;change(Syntax.NameComponent_eqb component(ScanTypes.bytes "rec"))with(Syntax.NameComponent_eqb component[114%nat;101%nat;99%nat]);rewrite Match;exact Checked.
   + subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;rewrite X64Words.eqb_refl in Run;cbn[negb bind]in Run.
     injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|]].
     unfold SourceRecIndices;change(Syntax.NameComponent_eqb component(ScanTypes.bytes "rec"))with(Syntax.NameComponent_eqb component[114%nat;101%nat;99%nat]);rewrite Match;exact I.
 - subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;rewrite X64Words.eqb_refl in Run;cbn[negb bind]in Run.
   injection Run as Signal Final;subst signal final;repeat split.
Qed.
Print Assumptions checker_inductive_rec_finish.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecFinish.v').write_text(TEXT)
 print('Generated actual recursor name-prefix/index-loop source validation.')
if __name__=='__main__':main()
