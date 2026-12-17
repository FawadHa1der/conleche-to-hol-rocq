"""Exact one-step cases and map-composition substitutions for the staged replay only."""
from hashlib import sha256
import re

from replay_hol_stage2 import require

# Keep the structural guards for the NIL and CONS branches. Repeated cases
# rewriting would also expand an unbounded recursive relation on the tail.
FOLD = 'SOURCE_SPLIT_INSTALL_RUN_FOLD'
UNITS = {
    1308: ('Source_split_trace', (FOLD,)),
    1314: ('Source_fueled_split', ('SOURCE_FUELED_SPLIT_NIL', 'SOURCE_FUELED_SPLIT_CONS')),
    1341: ('Source_actual_cached_fresh_formers', ('SOURCE_ACTUAL_CACHED_BLOCK_INDS_DATA',)),
    1342: ('Source_actual_cached_fresh_constructors',
           ('SOURCE_ACTUAL_CACHED_CTOR_PREFIX_FRESH', 'SOURCE_ACTUAL_CACHED_PASS_CTOR_PUSHES_FRESH')),
    1349: ('Source_actual_cached_install_run',
           ('SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL', 'SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS')),
}
ORIGINAL = {
    1308: '637879836c5dfdf3fde0ed587e0fab9523f9e8206ed655ef745570b8cd056b21',
    1314: '8d35a82550dea4abf27fbf17eb10a81ba451df8dc966476d0d7d7c5c2d4e6d00',
    1341: 'd486f25e71b269e2f6453e061c47785f0e594ece2dfebcb736302764692aff2c',
    1342: '88c2e8b7b6139e38f7fbcdac9af4f37a79800349f2c58b217746449474ebbae6',
    1349: 'ca8b41e17de09325b52e342e1ec8338898f0850cf85e445c68a50eef6a6c5753',
}
STAGED = {
    1308: '0d5743a217814db6a44ba143891a1dfec9353da844ef82b961a6799cb69b630c',
    1314: '05391c894dfe590dc93e58552eedec60941119b2da433f4b3787bb9dc43433ec',
    1341: '0e63b06fb4081192925222be1f52542f6e418935949b2757b393c07b8e3a9404',
    1342: 'dac1023485d0f191db69d6301ad642ba25596401ae26169a01b9eab86e6f25c6',
    1349: '1ee68b5bea73b63bf76defd03119f39ce5c2c4a0d843a19a83ed0df21dabb165',
}


def edits(i):
    if i == 1308:
        return [(b'   [REWRITE_TAC[source_split_install_run_cases;SOURCE_SPLIT_INSTALL_FOLD;',
                 b'   [REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_split_install_run_cases] THEN\n'
                 b'    REWRITE_TAC[SOURCE_SPLIT_INSTALL_FOLD;')]
    # lists.ml gives MAP_o with the composed function on the left.
    if i == 1341:
        before = [b'SOURCE_BLOCK_MEMBER_NAMES;MAP;MAP_MAP;o_DEF;ALL;FST;SND]']
    elif i == 1342:
        before = [b'REWRITE_TAC[MAP_MAP;o_DEF]', b'REWRITE_TAC[SOURCE_INDEXED_FRESH_NAMES;MAP_MAP;o_DEF']
    if i in (1341, 1342):
        return [(s,s.replace(b'MAP_MAP',b'GSYM MAP_o')) for s in before]
    cases = {1314:b'source_fueled_split_run_cases',1349:b'source_actual_cached_install_run_cases'}[i]
    return [(b'  REWRITE_TAC[' + cases + b';' + tail,
             b'  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[' + cases + b'] THEN\n'
             b'  REWRITE_TAC[' + tail)
            for tail in (b'distinctness "list"] THEN MESON_TAC[]',
                         b'distinctness "list";injectivity "list"] THEN MESON_TAC[]')]


def repair(i, data):
    require(i in UNITS and sha256(data).hexdigest() == ORIGINAL[i], 'unexpected original source')
    staged = data
    for proof, (before, after) in zip(UNITS[i][1], edits(i), strict=True):
        anchor = ('let ' + proof + ' = prove').encode()
        require(staged.count(anchor) == staged.count(before) == 1 and after not in staged
                and not any(s in before+after for s in (b'\x60', b';;')), 'wrong tactic count')
        start = staged.index(anchor)
        require(start < staged.index(before) < staged.index(b';;',start), 'wrong proof body')
        staged = staged.replace(before,after)
    require(sha256(staged).hexdigest() == STAGED[i] and
            re.findall(rb'\x60[^\x60]*\x60',data) == re.findall(rb'\x60[^\x60]*\x60',staged),
            'changed tactic substitution or quotation')
    return staged


def changes():
    return dict(source_changes=5, statements_changed=0,
                changed_modules=[v[0] for v in UNITS.values()],
                tactic_changes=[proof for _,proofs in UNITS.values() for proof in proofs],
                original_source_sha256={unit:ORIGINAL[i] for i,(unit,_) in UNITS.items()},
                staged_source_sha256={unit:STAGED[i] for i,(unit,_) in UNITS.items()})
