"""Four reversible row 1394 proof script substitutions.

The integrated segment always selects step=True. The source quotation and
the full original file must survive inversion, including the packet alias.
"""
from hashlib import sha256
import re

from replay_hol_stage2 import require

UNIT = 'Source_actual_cached_publication'
ORIGINAL = 'b0d4e8bfc18b37242a5bbaf2fae1bdbcef74d9bc4bda6b9779f7a729e465dc1d'
STAGED = {False: '2de9b591178f3cf7c518312ebf1405bba89f97bcd2686490ddcb4dd21f2755eb',
          True: '88883e4c11de418c389e8e253fdcd3f73e28ab0197c6f2f8e69039069743c094'}
# When requested, expand the saved-packet assumption at the same time as
# the conclusion. In the two traversals, retain the induction hypothesis
# across the existential intermediate state. For successful packets use
# the original GoodB equivalence at both the worker and theorem types.
SITES = [
    ('SOURCE_PUB_STEP_WELL', '3df2f2406721b1e20dbc07ecdd355755743b77ba99e672d4329936c127af100b',
     b'REWRITE_TAC[SOURCE_PUB_STEP;SOURCE_PUB_WELL] THEN',
     b'REWRITE_TAC[SOURCE_PUB_STEP;SOURCE_PUB_WELL;SOURCE_PUB_PACKET;LET_DEF;LET_END_DEF] THEN'),
    ('SOURCE_PUB_RUN_WELL', '874fc237f93407a66019780f9d4a828247d8df4a7a801334abf0f66a00894e4c',
     b'  MESON_TAC[SOURCE_PUB_STEP_WELL]',
     b'  ASM_MESON_TAC[SOURCE_PUB_STEP_WELL]'),
    ('SOURCE_PUB_RUN_PROMISE_STABLE', 'f8028b8a0824fda71389a6681a23da29d04e1ce9c4745ce57748123d659b112f',
     b'  MESON_TAC[SOURCE_PUB_STEP_PROMISE_STABLE]',
     b'  ASM_MESON_TAC[SOURCE_PUB_STEP_PROMISE_STABLE]'),
    ('SOURCE_PUB_PACKET_SUCCESS', 'c32fe92e45a130506d864c61867a9963b913bfc65868f3abfa5924fa5c914627',
     b'injectivity "source_pub_result";SOURCE_PUB_GOOD] THEN MESON_TAC[]',
     b'injectivity "source_pub_result";SOURCE_PUB_GOOD] THEN MESON_TAC[SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS]'),
]


def _apply(data, step, inverse):
    require(type(step) is bool, 'unknown publication variant')
    src, dst = (STAGED[step], ORIGINAL) if inverse else (ORIGINAL, STAGED[step])
    require(sha256(data).hexdigest() == src, 'wrong publication source')
    out = data
    for name,quote,a,b in SITES[0 if step else 1:]:
        before,after = (b,a) if inverse else (a,b)
        site = ('let ' + name + ' = prove').encode()
        require(out.count(site) == out.count(before) == 1 and after not in out
                and not any(k in a+b for k in (b'\x60',b';;')), 'wrong tactic site ' + name)
        start = out.index(site)
        stop = out.index(b';;',start)
        statement = re.search(rb'\x60([^\x60]*)\x60',out[start:stop])
        require(statement and sha256(statement[1]).hexdigest() == quote
                and before in out[start+statement.end():stop], 'wrong theorem ' + name)
        out = out.replace(before,after)
    require(sha256(out).hexdigest() == dst and
            re.findall(rb'\x60[^\x60]*\x60',out) == re.findall(rb'\x60[^\x60]*\x60',data),
            'changed publication bytes or quotation')
    return out


def restore(data, *, step=False):
    return _apply(data,step,True)


def repair(data, *, step=False):
    staged = _apply(data,step,False)
    require(restore(staged,step=step) == data, 'publication inversion failed')
    return staged
