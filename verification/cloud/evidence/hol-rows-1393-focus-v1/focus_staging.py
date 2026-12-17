"""Byte-for-byte reversible diagnostics for the row 1393 source only.

The staging routines are self-contained to avoid requiring a pending replay.
The original files are always read as pinned immutable inputs.
"""
from hashlib import sha256
import re

from hol_stage2_linux_audit_v1 import require

UNIT = 'Source_actual_cached_committed_trace'
PREFIX = 'source_actual_cached_committed'
NAMES = tuple(PREFIX.upper() + '_' + n for n in ('ZERO', 'SUCCESSOR'))
UNITS = {1393: (UNIT, NAMES)}
ORIGINAL = {1393: 'e580d9fa45e404301975b17d864716630eae174f74a88f237f06d8ff57108713'}
STAGED = {1393: '0ad5795177e5379e8455dc8a7d49ca7fa45ed3e2866f529e4ed0b9e47a0a7d9b'}
QUOTES = {
    NAMES[0]: '75402669dff046ef7cf6b9c3dee32a1e2a4f07f9099fff60dced49a4e0825dd9',
    NAMES[1]: '0019dfada44b4882a24a8cf8f65040df177abaddd38d8d222461418c78663a89',
}
LAND = b'  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_actual_cached_committed_cases] THEN\n'


def edits(i):
    require(i in UNITS, 'unreviewed proof site')
    # In the zero elimination the impossible equality is 0 = SUC n.
    # In the successor elimination each occurrence of GoodB may have a
    # different unused error type. Reduce both using the polymorphic lemma.
    return [
        (b'  REWRITE_TAC[source_actual_cached_committed_cases;NOT_SUC] THEN MESON_TAC[PAIR]',
         LAND + b'  REWRITE_TAC[NOT_SUC;GSYM NOT_SUC] THEN MESON_TAC[PAIR]'),
        (b'  REWRITE_TAC[source_actual_cached_committed_cases;NOT_SUC;SUC_INJ;PAIR_EQ] THEN MESON_TAC[]',
         LAND + b'  REWRITE_TAC[NOT_SUC;SUC_INJ;PAIR_EQ;SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS] THEN MESON_TAC[]'),
    ]


def _substitute(i, data, inverse):
    src, dst = (STAGED, ORIGINAL) if inverse else (ORIGINAL, STAGED)
    require(i in UNITS and sha256(data).hexdigest() == src[i], 'unexpected committed source')
    changed = data
    for proof, (a, b) in zip(UNITS[i][1], edits(i), strict=True):
        before, after = (b, a) if inverse else (a, b)
        anchor = ('let ' + proof + ' = prove').encode()
        require(changed.count(anchor) == changed.count(before) == 1 and after not in changed
                and not any(s in a + b for s in (b'\x60', b';;')), 'wrong cases edit')
        start = changed.index(anchor)
        end = changed.index(b';;', start)
        site = changed[start:end]
        quoted = re.findall(rb'\x60([^\x60]*)\x60', site)
        require(len(quoted) == 1 and sha256(quoted[0]).hexdigest() == QUOTES[proof]
                and site.endswith(before + b')'), 'wrong theorem or proof body')
        changed = changed.replace(before, after)
    require(sha256(changed).hexdigest() == dst[i] and
            re.findall(rb'\x60[^\x60]*\x60', changed) == re.findall(rb'\x60[^\x60]*\x60', data),
            'unapproved staged bytes or changed HOL quotation')
    return changed


def unrepair(i, data):
    return _substitute(i, data, True)


def repair(i, data):
    staged = _substitute(i, data, False)
    require(unrepair(i, staged) == data, 'cases substitution is not reversible')
    return staged


ORIGINAL_NAMES = [PREFIX + '_' + n for n in ('rules', 'induct', 'cases')]
CLOSED_NAMES = [PREFIX + '_closed_' + n for n in ('rules', 'induct', 'cases')]
EQUIV = PREFIX + '_equiv'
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
    source, target = (SHA256, STAGED[1393]) if inverse else (STAGED[1393], SHA256)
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
    return unrepair(1393, _swap(data, True))


def diagnostic(data):
    out = _swap(repair(1393, data), False)
    require(restore(out) == data, 'irreversible normalized induction stage')
    return out
