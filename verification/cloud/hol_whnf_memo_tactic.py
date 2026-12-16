"""Specialize the unary memo theorem at the omitted row 114 export."""

import hol_whnf_tactics

# Keep the original nine checked tactics and the diagnostic hashes intact.
_UNIT = 'Source_cached_whnf_loop'
TACTICS = {
    _UNIT: (
        'fe127076a0dc8aa3831c881ead8cefe0eb2fca0e9e07f04926e21948d37c58e3',
        hol_whnf_tactics.TACTICS[_UNIT][1] + [
            (br'''  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth (CONJUNCTS inputs) in
    let memo = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY]
      (SPECL [`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;
        `source_cachedWhnfBody r fe`;`d:num`;`e:kexpr`;`st:source_cached_state`;
        `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_MEMO_UNARY_FROM_BODY) in
    MATCH_MP_TAC memo THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (f 0);ACCEPT_TAC (f 1);ACCEPT_TAC (f 2);ACCEPT_TAC (f 3);
      ACCEPT_TAC (f 6);ACCEPT_TAC (f 7);
      REPEAT GEN_TAC THEN DISCH_THEN(fun run ->
        let ok,more = CONJ_PAIR(MATCH_MP SOURCE_CACHED_WHNF_BODY_SIMULATION
          (end_itlist CONJ [f 0;f 4;f 5;f 6;f 7;run])) in
        ACCEPT_TAC(CONJ ok (CONJUNCT2 more)));
      ACCEPT_TAC (f 8)])''',
             br'''  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;
    `source_cachedWhnfBody r fe`;`d:num`;`e:kexpr`;`st:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_BODY_SIMULATION];MESON_TAC[]]'''),
        ]),
}
