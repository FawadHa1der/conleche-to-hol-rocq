"""Diagnostic only. Normalize exactly one successful GoodB occurrence.

This stage is separate from hol_committed_tactics.repair. No source or
quotation may be changed in place. Both the expanded and original triples
must be audited along with their universally quantified equivalence. The
substitution is intentionally not called by the default source selector.
"""
from hashlib import sha256
import re

import hol_committed_tactics as t
from replay_hol_stage2 import require

ORIGINAL_NAMES = [t.PREFIX + '_' + n for n in ('rules', 'induct', 'cases')]
CLOSED_NAMES = [t.PREFIX + '_closed_' + n for n in ('rules', 'induct', 'cases')]
EQUIV = t.PREFIX + '_equiv'
SHA256 = '8734767520a1b888de4083fbb6ddb1f4feb2f14c138d0fc5d370a2750f8e7fae'
BEFORE = b' source_actual_cached_committed_cases = new_inductive_definition\n'
AFTER = b''' source_actual_cached_committed_cases,
 source_actual_cached_committed_closed_rules,source_actual_cached_committed_closed_induct,
 source_actual_cached_committed_closed_cases,source_actual_cached_committed_equiv =
 (fun clauses ->
   let rel = match frees clauses with
     | [v] when fst(dest_var v) = "source_actualCachedCommitted" -> v
     | _ -> failwith "unexpected committed relation head" in
   let vars,step = strip_forall(rand clauses) in
   let guard = lhand (funpow 4 rand (lhand step)) in
   if length vars <> 18 || length(type_vars_in_term clauses) <> 1 ||
      type_vars_in_term guard <> type_vars_in_term clauses ||
      type_vars_in_term rel <> [] then failwith "unexpected committed type schema";
   let good = REWR_CONV SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS in
   let expand = RAND_CONV (funpow 18 BINDER_CONV
     (LAND_CONV (funpow 4 RAND_CONV (LAND_CONV good)))) in
   let eq = expand clauses in
   let expanded = rand(concl eq) in
   if type_vars_in_term expanded <> [] then failwith "open expanded rules";
   let equiv = GEN rel eq in
   let rr,ii,cc = new_inductive_definition expanded in
   let actual = mk_const(fst(dest_var rel),[]) in
   let rules = EQ_MP (SYM(SPEC actual equiv)) rr in
   let r = fst(dest_forall(concl ii)) in
   let bridge = SPEC r equiv in
   let premise = lhand(concl bridge) in
   let induct = GEN r (DISCH premise
     (MP (SPEC r ii) (EQ_MP bridge (ASSUME premise)))) in
   let args,body = strip_forall(concl cc) in
   let local,_ = strip_exists(rand(rand body)) in
   if length args <> 13 || length local <> 7 then failwith "unexpected case binders";
   let sub = fst(chop_list 9 args) @ [hd local;el 10 args] @ tl local @ [el 12 args] in
   let reversed = SYM(good(vsubst (zip sub vars) guard)) in
   let restore tm =
     if aconv tm (lhand(concl reversed)) then reversed
     else failwith "unexpected committed step guard" in
   let recover = funpow 13 BINDER_CONV (RAND_CONV (RAND_CONV
     (funpow 7 BINDER_CONV (funpow 6 RAND_CONV (LAND_CONV restore))))) in
   let cases = CONV_RULE recover cc in
   rules,induct,cases,rr,ii,cc,equiv)
'''


def _swap(data, inverse):
    source, target = (SHA256, t.STAGED[1393]) if inverse else (t.STAGED[1393], SHA256)
    before, after = (AFTER, BEFORE) if inverse else (BEFORE, AFTER)
    require(sha256(data).hexdigest() == source and data.count(before) == 1 and after not in data,
            'wrong input for committed normalization')
    out = data.replace(before, after)
    require(sha256(out).hexdigest() == target
            and out.count(b'new_inductive_definition') == 1
            and re.findall(rb'\x60[^\x60]*\x60', out) == re.findall(rb'\x60[^\x60]*\x60', data),
            'unexpected normalized bytes or altered source quotations')
    return out


def restore(data):
    return t.restore(1393, _swap(data, True))


def diagnostic(data):
    out = _swap(t.repair(1393, data), False)
    require(restore(out) == data, 'irreversible normalized induction stage')
    return out
