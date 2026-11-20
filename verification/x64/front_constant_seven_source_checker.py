#!/usr/bin/env python3
"""Enhance actual constant semantics with preservation of all seven earlier stores."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** End-to-end actual node_const semantics: original parsed payloads,
    real getters, pool loader, list interner and constant interner establish
    the exact Syntax.EConst in the final concrete memory. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaHandle AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaLiteralPoolBounded AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListRelation AguaLArenaUniverseListSyntax
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLArenaFullExprMemory
 AguaLFrontNameTable AguaLFrontNameMeaning AguaLFrontLevelTable AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontConstantPrefixFrame AguaLFrontConstantMemoryFrame AguaLFrontConstantStateFrame AguaLFrontConstantListFrame AguaLFrontConstantLiteralFrame
 AguaCheckerSourceProgram AguaCheckerFrontConstantLists AguaCheckerFrontConstantArena AguaCheckerFrontConstantSevenArena AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaLiteralPoolBounded AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListRelation AguaLArenaUniverseListSyntax
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension AguaLArenaFullExprMemory
 AguaLFrontNameTable AguaLFrontNameMeaning AguaLFrontLevelTable AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontConstantPrefixFrame AguaLFrontConstantMemoryFrame AguaLFrontConstantStateFrame AguaLFrontConstantListFrame AguaLFrontConstantLiteralFrame.
Import AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_const_seven_source names levels lists graph fuel s a b nameId ids values final nameHandles nameValues levelHandles levelValues:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->FrontNameTable(heap s)nameHandles nameValues->
 FrontLevelTable levels(heap s)levelHandles levelValues->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 TripleExprStores graph(heap s)->LiteralPoolBounded(heap s)->ExprObserved graph(heap s)->ConstExprStore graph(heap s)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->NaturalValue a nameId->ListPointer(heap s)b ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_const"[a;b]s=Ok(values,final)->
 U(hd(W 0)values)<hmodulus->
 locals final=locals s /\PoolOK(heap final) /\NameLevelState names levels(heap final) /\NamePoolBounded(heap final) /\
 FrontLevelTable levels(heap final)levelHandles levelValues /\UniverseListPoolBounded(heap final) /\LiteralPoolBounded(heap final) /\
 exists lists' graph' value name us nf lf,values=[value] /\
 UniverseListColumns(heap final)(universeListsOpen lists')(persistentUniverseLists lists')(scratchUniverseLists lists') /\
 UniverseListsObserved lists'(heap final) /\UniverseListViewsExtend lists lists' /\
 TripleExprStores graph'(heap final) /\ExprObserved graph'(heap final) /\ConstExprStore graph'(heap final) /\ExprViewsExtend graph graph' /\
 table_get nameValues nameId=Some name /\table_get_list levelValues ids=Some us /\
 denoteFullMemoryExpr levels(heap final)nf lf 1 value=Some(Syntax.EConst name us).
Proof.
 intros Pool Bounds State Names Levels ListBounds Lists Stores LitBounds Observed Store Size Natural Pointer Run Fit.
 destruct(checker_node_const_lists names levels lists fuel s a b nameId ids values final nameHandles nameValues levelHandles levelValues
 Pool Bounds State Names Levels ListBounds Lists Size Natural Pointer Run)
 as(sl & nh & lh & returned & name & us & lists' & nf & lf & Local & Prefix & NFit & LFit & PoolL & StateL & BoundsL & LevelsL & ListBoundsL & ListsL & ObservedL & ExtendL & NameGet & NameMeaning & ListGet & ListMeaning & Constant & Values).
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(checker_intern_const_seven_stores graph fuel sl nh lh returned final
 (triple_stores_constant_prefix graph _ _ Prefix Stores)(constant_prefix_observed graph _ _ Prefix LitBounds Observed)(constant_prefix_store graph _ _ Prefix Store)Constant Fit)
 as(Frame & LocalFinal & graph' & value & Returned & StoresFinal & ObservedFinal & StoreFinal & ExtendFinal & View).
 assert(StateFinal:NameLevelState names levels(heap final))by(eapply constant_extra_name_level_state;eassumption).
 assert(NameFinal:FrontNameMeaning(heap final)nh name).
 { exact(front_name_meaning_extend names names _ _ nh name(state_names _ _ _ StateL)(state_names _ _ _ StateFinal)(fun _ _ H=>H)NameMeaning). }
 assert(ListFinal:denoteMemoryUniverseList levels(heap final)nf lf lh=Some us).
 { exact(constant_list_meaning lists' names levels _ _ nf lf lh us Frame StateL ListsL ListMeaning). }
 destruct(full_memory_const names levels(heap final)value nh lh name us nf lf(state_names _ _ _ StateFinal)View NameFinal ListFinal)
 as[commonNameFuel Full].
 split;[now rewrite LocalFinal,Local|split].
 - exact(constant_storage_pool _ _(checker_constant_storage_frame fuel "intern_const"[nh;lh]sl returned final eq_refl Constant)PoolL).
 - split;[exact StateFinal|split].
   + exact(constant_extra_name_bounded _ _ Frame BoundsL).
   + split;[exact(constant_level_table_frame names levels _ _ levelHandles levelValues Frame StateL LevelsL)|split].
     * exact(constant_list_bounded _ _ Frame ListBoundsL).
     * split;[exact(constant_literal_bound _ _ Frame(constant_prefix_literal_bound _ _ Prefix LitBounds))|].
       exists lists',graph',value,name,us,commonNameFuel,lf;split.
       -- rewrite Values,Returned;reflexivity.
       -- pose proof(constant_list_columns _ _ _ _ _ Frame ListsL)as ListsFinal.
          exact(conj ListsFinal(conj(universe_list_store_observed lists' _ (proj1 ListsFinal))
          (conj ExtendL(conj StoresFinal(conj ObservedFinal(conj StoreFinal(conj ExtendFinal(conj NameGet(conj ListGet Full))))))))).
Qed.
Print Assumptions checker_node_const_seven_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontConstantSevenSource.v').write_text(TEXT)
 print('Generated AguaCheckerFrontConstantSevenSource.v.')
if __name__=='__main__':main()
