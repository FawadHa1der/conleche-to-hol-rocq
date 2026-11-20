#!/usr/bin/env python3
"""Compose actual mixed-eight expressions with complete concrete arena/source-ID meanings."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** All eight implemented nonliteral expression constructors execute the
    original apply_expr. Concrete list hydration and constant stores are part
    of the invariant, with no externally supplied leaf interpretation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload
 AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListSyntax
 AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontSevenLineFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources
 AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprLift AguaLFrontConstantRestore AguaLFrontNameTable
 AguaCheckerSourceProgram AguaCheckerFrontSevenSourceState AguaCheckerFrontConstantSevenApply.
Import ListNotations ScanTypes X64Words AguaL AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload
 AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListSyntax
 AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontSevenLineFrame AguaLFrontSevenAuxiliaryFrame AguaLFrontSevenAuxiliaryResources
 AguaLFrontFullMemoryExprTable AguaLFrontFullMemoryExprLift AguaLFrontConstantRestore AguaLFrontNameTable.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_eight_source names levels lists graph fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(LRExpr i(eightScanRecord record))tag index a b c->
 EightSourceState names levels lists graph(heap s)handles nameHandles levelHandles st->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists lists' graph' value st',
 applyLine st(eightFrontendLine i record)=inr st' /\
 EightSourceState names levels lists' graph'(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st.
Proof.
 intros Payload[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Size Run.
 destruct record as[record|nameId ids].
 - destruct Exprs as[nf[lf Exprs]].
   assert(Initial:SevenSourceState names levels(denoteMemoryUniverseList levels(heap s)nf lf)graph(heap s)handles levelHandles st).
   { constructor;try assumption;[exists nf,lf;exact Exprs|exists nameHandles;exact Names]. }
   destruct(checker_apply_seven_source names levels(denoteMemoryUniverseList levels(heap s)nf lf)graph fuel s i record tag index a b c returned final handles levelHandles st Payload Initial Run)
   as(Returned & Locals & graph' & value & st' & Applied & After & NamesEq & LevelsEq & DeclsEq & Frame).
   destruct After as[Shared' Observed' Stores' Exprs' Levels' Names'].
   pose proof(seven_line_auxiliary _ _ Frame)as Auxiliary.
   pose proof(auxiliary_list_columns _ _ _ _ _ Auxiliary Lists)as Lists'.
   destruct(restore_constant_stores graph graph'(heap final)Observed' Stores'(auxiliary_constants graph _ _ Auxiliary Consts))
   as(ObservedRestored & StoresRestored & ConstsRestored & GraphExtend).
   assert(ExprsRestored:FrontFullMemoryExprTable levels(restoreConstantGraph graph graph')(heap final)((i,value)::handles)(st_exprs st')).
   { apply(full_memory_expr_lift names levels lists lists graph' (restoreConstantGraph graph graph')(heap s)(heap final)nf lf).
     - exact(state_names _ _ _ Shared).
     - exact(state_names _ _ _ Shared').
     - exact(universe_list_store_observed lists _ (proj1 Lists)).
     - exact(universe_list_store_observed lists _ (proj1 Lists')).
     - intros h xs Read;exact Read.
     - exact GraphExtend.
     - exact Exprs'. }
   split;[exact Returned|split;[exact Locals|]].
   exists lists,(restoreConstantGraph graph graph'),value,st';split;[exact Applied|split].
   + constructor;try assumption.
     * exact(auxiliary_pool _ _ Auxiliary Pool).
     * exact(auxiliary_names _ _ Auxiliary NameBounds).
     * exact(auxiliary_literals _ _ Auxiliary LitBounds).
     * exact(auxiliary_list_bounds _ _ Auxiliary ListBounds).
     * rewrite NamesEq;exact(seven_line_name_table names levels _ _ nameHandles(st_names st)Frame Shared Names).
   + exact(conj NamesEq(conj LevelsEq DeclsEq)).
 - change(AguaLFrontSourcePayloadNatural.AguaLFrontSourcePayloadNatural.NaturalValue index i /\
     tag=W 15 /\AguaLFrontSourcePayloadNatural.AguaLFrontSourcePayloadNatural.NaturalValue a nameId /\
     AguaLFrontSourceConstantPayload.AguaLFrontSourceConstantPayload.ListPointer(heap s)b ids)in Payload.
   destruct Payload as[Index[Tag[Natural Pointer]]];subst tag.
   destruct(checker_apply_const_seven_source names levels lists graph(Datatypes.S fuel)s index a b c i nameId ids returned final
   nameHandles(st_names st)levelHandles(st_levels st)handles(st_exprs st)
   Pool NameBounds Shared Names Levels ListBounds Lists Stores LitBounds Observed Consts Exprs Size Index Natural Pointer Run)
   as(Returned & Locals & IndexEq & Fresh & Pool' & Shared' & NameBounds' & Names' & Levels' & ListBounds' & LitBounds' & lists' & graph' & value & name & us & Lists' & ListObserved & ListExtend & Stores' & Observed' & Consts' & GraphExtend & NameGet & ListGet & Exprs').
   split;[exact Returned|split;[exact Locals|]].
   exists lists',graph',value,(mkStateD(st_names st)(st_levels st)((i,Syntax.EConst name us)::st_exprs st)(st_decls st));split.
   + cbn[eightFrontendLine applyLine];rewrite Fresh,NameGet,ListGet;reflexivity.
   + split;[constructor;assumption|repeat split;reflexivity].
Qed.
Print Assumptions checker_apply_eight_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontEightSourceState.v').write_text(TEXT)
 print('Generated actual mixed-eight source-state preservation.')
if __name__=='__main__':main()
