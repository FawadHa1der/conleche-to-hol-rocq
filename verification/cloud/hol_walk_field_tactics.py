"""Reversible proof tactics for the cached walks, installation and fields.

Rows 138–156 contain 75 tactic edits. Row 154 is unchanged. Each source
digest is computed before the separate lexer pass at row 147. The walk
and field diagnostics exercised only their selected proofs.
"""

TACTICS = {
    'Source_bool_dag_memo': (
        '30335c095c6e34abadedefef07ba2f9e4db74b0c5d2d89df22bf54f2437efe00',
        [
            # SOURCE_BOOL_MEMO_INSERT_GOOD
            (br'''
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!q. source_boolMemoLookup(source_boolMemoInsert key node depth value memo)q=
     if q=key then SOME(node,depth,value) else source_boolMemoLookup memo q`
   (fun lookup -> REWRITE_TAC[SOURCE_BOOL_MEMO_GOOD;lookup]) THENL
   [STRUCT_CASES_TAC(ISPEC `memo:(num->(kexpr#num#bool)option)option` (cases "option")) THEN
    REWRITE_TAC[SOURCE_BOOL_MEMO_LOOKUP;SOURCE_BOOL_MEMO_INSERT;LET_DEF;LET_END_DEF];
    DISCH_THEN(fun given ->
      REPEAT GEN_TAC THEN COND_CASES_TAC THENL
       [REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
        DISCH_THEN(fun eqs ->
          EVERY(map (SUBST1_TAC o SYM) (CONJUNCTS eqs)) THEN ACCEPT_TAC(CONJUNCT2 given));
        MATCH_ACCEPT_TAC(CONJUNCT1 given)])])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BOOL_MEMO_GOOD;SOURCE_BOOL_MEMO_INSERT;
    SOURCE_BOOL_MEMO_LOOKUP;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `memo:(num->(kexpr#num#bool)option)option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BOOL_MEMO_LOOKUP] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";distinctness "option";PAIR_EQ] THEN
  ASM_MESON_TAC[])'''),
            # SOURCE_BOOL_MEMO_HIT_CORRECT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let good = REWRITE_RULE[SOURCE_BOOL_MEMO_GOOD] (CONJUNCT1 inputs) in
    let found = CONJUNCT2 inputs in
    DISJ_CASES_THEN2
      (fun miss -> MP_TAC found THEN REWRITE_TAC[SOURCE_BOOL_MEMO_HIT;miss;distinctness "option"])
      (X_CHOOSE_THEN `entry:kexpr#num#bool` (fun hit ->
        let read = SPECL [`key:num`;`FST(entry:kexpr#num#bool)`;
          `FST(SND(entry:kexpr#num#bool))`;`SND(SND(entry:kexpr#num#bool))`] good in
        let correct = MP (REWRITE_RULE[PAIR] read) hit in
        MP_TAC found THEN REWRITE_TAC[SOURCE_BOOL_MEMO_HIT;hit] THEN
        COND_CASES_TAC THENL
         [POP_ASSUM(fun tests ->
            REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(fun eq ->
              ACCEPT_TAC(TRANS (SYM eq) (REWRITE_RULE[tests] correct))));
          REWRITE_TAC[distinctness "option"]]))
      (ISPEC `source_boolMemoLookup memo key` (cases "option"))))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BOOL_MEMO_HIT] THEN
  STRUCT_CASES_TAC(ISPEC `source_boolMemoLookup memo key`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option";distinctness "option"] THEN
  MESON_TAC[SOURCE_BOOL_MEMO_GOOD;PAIR])'''),
            # SOURCE_BOOL_MEMO_SHARED_CORRECT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let good = CONJUNCT1 inputs in
    let rec_ok = REWRITE_RULE[SOURCE_BOOL_RESULT_OK] (CONJUNCT2 inputs) in
    let simplify branch =
      REWRITE_TAC[SOURCE_BOOL_MEMO_SHARED;LET_DEF;LET_END_DEF;branch;
        SOURCE_BOOL_RESULT_OK;FST;SND] in
    DISJ_CASES_THEN2
      (fun miss ->
        let answer,after = CONJ_PAIR rec_ok in
        let saved = MATCH_MP SOURCE_BOOL_MEMO_INSERT_GOOD (CONJ after answer) in
        simplify miss THEN CONJ_TAC THENL [ACCEPT_TAC answer;MATCH_ACCEPT_TAC saved])
      (X_CHOOSE_THEN `stored:bool` (fun hit ->
        let answer = MATCH_MP SOURCE_BOOL_MEMO_HIT_CORRECT (CONJ good hit) in
        simplify hit THEN ACCEPT_TAC(CONJ answer good)))
      (ISPEC `source_boolMemoHit node depth memo ((key:kexpr->num->num)node depth)`
        (cases "option"))))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BOOL_MEMO_SHARED;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_boolMemoHit node depth memo((key:kexpr->num->num)node depth)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BOOL_RESULT_OK;FST;SND] THEN
  ASM_MESON_TAC[SOURCE_BOOL_RESULT_OK;SOURCE_BOOL_MEMO_HIT_CORRECT;SOURCE_BOOL_MEMO_INSERT_GOOD])'''),
            # SOURCE_BOOL_MEMO_COLLISION_MISS
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    DISJ_CASES_THEN (fun different ->
      REWRITE_TAC[SOURCE_BOOL_MEMO_HIT;CONJUNCT1 inputs;FST;SND;different])
      (CONJUNCT2 inputs)))''',
             br'''
  SIMP_TAC[SOURCE_BOOL_MEMO_HIT;FST;SND] THEN MESON_TAC[])'''),
            # SOURCE_GUARD_ENTER_CORRECT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    REWRITE_TAC[SOURCE_GUARD_ENTER] THEN COND_CASES_TAC THENL
     [ACCEPT_TAC(CONJUNCT2 inputs);
      MATCH_ACCEPT_TAC(MATCH_MP SOURCE_BOOL_MEMO_SHARED_CORRECT inputs)]))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GUARD_ENTER] THEN COND_CASES_TAC THEN
  MESON_TAC[SOURCE_BOOL_MEMO_SHARED_CORRECT])'''),
            # SOURCE_GUARD_SEQUENCE_CORRECT
            (br'''
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_GUARD_SEQUENCE;LET_DEF;LET_END_DEF;SOURCE_BOOL_RESULT_OK] THEN
  DISCH_THEN(fun inputs ->
    let answer,good = CONJ_PAIR(CONJUNCT1 inputs) in
    let rest = MATCH_MP (CONJUNCT2 inputs) good in
    ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[answer;good;rest]))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GUARD_SEQUENCE;LET_DEF;LET_END_DEF;SOURCE_BOOL_RESULT_OK] THEN
  STRIP_TAC THEN ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[])'''),
        ],
    ),
    'Source_cached_resolution_walk': (
        'c033803836469eb3953f29e3c8baa555d1b109db65c1084a2d452af80ae86395',
        [
            # SOURCE_INDEXED_CONSTS_RESOLVE_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookup ->
    SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN MATCH_MP_TAC expr_INDUCT THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_CONSTS_RESOLVE;SOURCE_CONSTS_RESOLVE;
      GSYM ALL_MEM;SOURCE_INDEXED_RESOLVED;SOURCE_RESOLVED;lookup]))''',
             br'''
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INDEXED_CONSTS_RESOLVE;SOURCE_CONSTS_RESOLVE;
    SOURCE_INDEXED_RESOLVED;SOURCE_RESOLVED;GSYM ALL_MEM] THEN ASM_MESON_TAC[])'''),
            # SOURCE_CACHED_RESOLVE_WALK_CORRECT
            (br'''
  REPEAT GEN_TAC THEN
  SPEC_TAC(`memo:(num->(kexpr#num#bool)option)option`,
           `memo:(num->(kexpr#num#bool)option)option`) THEN
  SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN MATCH_MP_TAC expr_INDUCT THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_RESOLVE_WALK;SOURCE_INDEXED_CONSTS_RESOLVE] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  (fun ((_,w)as goal) ->
    let _,args = strip_comb w in
    let spec = List.hd args in
    let enter = BETA_RULE(ISPEC spec SOURCE_GUARD_ENTER_CORRECT) in
    let sequence = ISPEC spec SOURCE_GUARD_SEQUENCE_CORRECT in
    let pair = ISPEC spec SOURCE_BOOL_RESULT_PAIR in
    let ready = FIRST_ASSUM ACCEPT_TAC in
    let rec finish g =
      FIRST [MATCH_MP_TAC pair THEN ready;
             MATCH_MP_TAC enter THEN CONJ_TAC THENL
              [ready;FIRST_ASSUM MATCH_MP_TAC THEN ready];
             MATCH_MP_TAC sequence THEN CONJ_TAC THENL
              [finish;GEN_TAC THEN DISCH_TAC THEN finish];
             (fun (_,term) -> failwith("resolve walk: "^string_of_term term))] g in
    finish goal))''',
             br'''
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_RESOLVE_WALK;SOURCE_INDEXED_CONSTS_RESOLVE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  (fun ((asl,w)as goal)->
   let _,args=strip_comb w in let spec=List.hd args in
   ASM_MESON_TAC[BETA_RULE(ISPEC spec SOURCE_GUARD_ENTER_CORRECT);
     ISPEC spec SOURCE_GUARD_SEQUENCE_CORRECT;ISPEC spec SOURCE_BOOL_RESULT_PAIR]goal))'''),
            # SOURCE_CACHED_CONSTS_RESOLVE_SPEC
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CONSTS_RESOLVE] THEN
  MP_TAC(SPECL[`e:kexpr`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `fe:source_indexed_env`;`NONE:(num->(kexpr#num#bool)option)option`]SOURCE_CACHED_RESOLVE_WALK_CORRECT) THEN
  REWRITE_TAC[SOURCE_BOOL_MEMO_EMPTY_GOOD;SOURCE_BOOL_RESULT_OK] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CONSTS_RESOLVE] THEN
  MP_TAC(SPECL[`e:kexpr`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `fe:source_indexed_env`;`NONE:(num->(kexpr#num#bool)option)option`]SOURCE_CACHED_RESOLVE_WALK_CORRECT) THEN
  REWRITE_TAC[SOURCE_BOOL_MEMO_EMPTY_GOOD;SOURCE_BOOL_RESULT_OK] THEN MESON_TAC[])'''),
            # SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CONSTS_RESOLVE_SPEC] THEN
  MATCH_ACCEPT_TAC SOURCE_INDEXED_CONSTS_RESOLVE_EQ)''',
             br'''
  MESON_TAC[SOURCE_CACHED_CONSTS_RESOLVE_SPEC;SOURCE_INDEXED_CONSTS_RESOLVE_EQ])'''),
        ],
    ),
    'Source_cached_parameter_cutoff': (
        '0cbaef1b837826a63bd9d492f5cf89da2ea57e7177b05e194e438878c2006877',
        [
            # SOURCE_LEVEL_PARAMS_MONO
            (br'''
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN(fun subset ->
    SPEC_TAC(`u:klevel`,`u:klevel`) THEN MATCH_MP_TAC level_INDUCT THEN
    REWRITE_TAC[SOURCE_LEVEL_PARAMS] THEN REPEAT STRIP_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC subset THEN FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]))''',
             br'''
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LEVEL_PARAMS] THEN ASM_MESON_TAC[])'''),
            # SOURCE_EXPR_PARAMS_MONO
            (br'''
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN(fun subset ->
    let lift = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] SOURCE_LEVEL_PARAMS_MONO) subset in
    SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN MATCH_MP_TAC expr_INDUCT THEN
    REWRITE_TAC[SOURCE_EXPR_PARAMS;GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           MATCH_MP_TAC lift THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]))''',
             br'''
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS;GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_LEVEL_PARAMS_MONO])'''),
            # SOURCE_EXPR_NO_LP_PARAMS
            (br'''
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`[]:kname list`;`ps:kname list`] SOURCE_EXPR_PARAMS_MONO) THEN
  REWRITE_TAC[SOURCE_EXPR_HAS_LP;MEM])''',
             br'''
  REWRITE_TAC[SOURCE_EXPR_HAS_LP] THEN MESON_TAC[SOURCE_EXPR_PARAMS_MONO;MEM])'''),
            # SOURCE_PARAMS_ENTER_CORRECT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    REWRITE_TAC[SOURCE_PARAMS_ENTER] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPEC `\e:kexpr depth:num. source_exprParams ps e`
        SOURCE_GUARD_ENTER_CORRECT)) THEN ACCEPT_TAC inputs;
      POP_ASSUM(fun cutoff ->
        REWRITE_TAC[MATCH_MP SOURCE_EXPR_NO_LP_PARAMS cutoff] THEN
        MATCH_MP_TAC SOURCE_BOOL_RESULT_PAIR THEN ACCEPT_TAC(CONJUNCT1 inputs))]))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARAMS_ENTER] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPEC `\e:kexpr depth:num. source_exprParams ps e` SOURCE_GUARD_ENTER_CORRECT)) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_EXPR_NO_LP_PARAMS;SOURCE_BOOL_RESULT_PAIR]])'''),
        ],
    ),
    'Source_cached_parameter_walk': (
        '694df4891bcbe609c61a1610c03a633ccb7f888bd4701b86a3106d04d6ccc67f',
        [
            # SOURCE_CACHED_PARAMS_WALK_CORRECT
            (br'''
  REPEAT GEN_TAC THEN
  SPEC_TAC(`memo:(num->(kexpr#num#bool)option)option`,
           `memo:(num->(kexpr#num#bool)option)option`) THEN
  SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN MATCH_MP_TAC expr_INDUCT THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_PARAMS_WALK;SOURCE_EXPR_PARAMS] THEN
  (fun ((_,w)as goal) ->
    let _,args = strip_comb w in
    let spec = List.hd args in
    let enter = ISPEC `ps:kname list` SOURCE_PARAMS_ENTER_CORRECT in
    let sequence = ISPEC spec SOURCE_GUARD_SEQUENCE_CORRECT in
    let pair = ISPEC spec SOURCE_BOOL_RESULT_PAIR in
    let ready = FIRST_ASSUM ACCEPT_TAC in
    let rec finish g =
      FIRST [MATCH_MP_TAC pair THEN ready;
             MATCH_MP_TAC enter THEN CONJ_TAC THENL
              [ready;FIRST_ASSUM MATCH_MP_TAC THEN ready];
             MATCH_MP_TAC sequence THEN CONJ_TAC THENL
              [finish;GEN_TAC THEN DISCH_TAC THEN finish];
             (fun (_,term) -> failwith("params walk: "^string_of_term term))] g in
    finish goal))''',
             br'''
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_PARAMS_WALK;SOURCE_EXPR_PARAMS] THEN
  (fun ((asl,w)as goal)->
   let _,args=strip_comb w in let spec=List.hd args in
   ASM_MESON_TAC[ISPEC `ps:kname list` SOURCE_PARAMS_ENTER_CORRECT;
     ISPEC spec SOURCE_GUARD_SEQUENCE_CORRECT;ISPEC spec SOURCE_BOOL_RESULT_PAIR]goal))'''),
            # SOURCE_CACHED_PARAMS_DEFINED_SPEC
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PARAMS_DEFINED] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
      `ps:kname list`;`NONE:(num->(kexpr#num#bool)option)option`]SOURCE_CACHED_PARAMS_WALK_CORRECT) THEN
    REWRITE_TAC[SOURCE_BOOL_MEMO_EMPTY_GOOD;SOURCE_BOOL_RESULT_OK] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    POP_ASSUM(fun cutoff -> REWRITE_TAC[MATCH_MP SOURCE_EXPR_NO_LP_PARAMS cutoff])])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PARAMS_DEFINED] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
      `ps:kname list`;`NONE:(num->(kexpr#num#bool)option)option`]SOURCE_CACHED_PARAMS_WALK_CORRECT) THEN
    REWRITE_TAC[SOURCE_BOOL_MEMO_EMPTY_GOOD;SOURCE_BOOL_RESULT_OK] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_EXPR_NO_LP_PARAMS]])'''),
        ],
    ),
    'Source_split_checks': (
        '3328d34777734299c84a662475725d91c95ac5f253bde65ab22f233694d77ac5',
        [
            # SOURCE_SPLIT_HEADER_RUN
            (br'''
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_HEADER;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;EXISTS_BOOL_THM] THEN
  CONV_TAC CONJ_ACI_RULE)''',
             br'''
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_HEADER;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[])'''),
            # SOURCE_SPLIT_VALUE_RUN
            (br'''
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_VALUE;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;EXISTS_BOOL_THM] THEN
  CONV_TAC CONJ_ACI_RULE)''',
             br'''
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_VALUE;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[])'''),
            # SOURCE_SPLIT_GROUP_RUN
            (br'''
  REPEAT GEN_TAC THEN ASM_CASES_TAC `kind=SourceSplitThm` THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_CHECK_GROUP;SOURCE_SPLIT_GROUP_CV;
    SOURCE_SPLIT_GROUP_VALUE;SOURCE_SPLIT_GROUP_KIND;LET_DEF;LET_END_DEF;
    SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;EXISTS_BOOL_THM;injectivity "sum";
    SOURCE_SPLIT_VALUE_RUN;SOURCE_LIFT_FUELED_TRUE] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
  REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN CONV_TAC CONJ_ACI_RULE)''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_CHECK_GROUP;SOURCE_SPLIT_GROUP_CV;
    SOURCE_SPLIT_GROUP_VALUE;SOURCE_SPLIT_GROUP_KIND;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  ASM_CASES_TAC `kind=SourceSplitThm` THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;
    SOURCE_LIFT_FUELED_TRUE;injectivity "sum"] THEN
  MESON_TAC[SOURCE_SPLIT_VALUE_RUN])'''),
            # SOURCE_SPLIT_CHECKED_CALLS
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let header,rest = CONJ_PAIR inputs in
    let either,group = CONJ_PAIR rest in
    X_CHOOSE_THEN `st:kexpr` (X_CHOOSE_THEN `u:klevel` (X_CHOOSE_THEN `ty:kexpr` (fun work ->
      let part = List.nth(CONJUNCTS work) in
      let checked = DISJ_CASES either
        (CONJUNCT2(MP (part 2) (ASSUME(lhand(concl either)))))
        (ASSUME(rand(concl either))) in
      REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_CHECK_VALUE_RUN;
        REWRITE_RULE[SOURCE_SPLIT_HEADER_RUN] header;
        REWRITE_RULE[SOURCE_SPLIT_VALUE_RUN] checked] THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`st:kexpr`;`u:klevel`] THEN
        ACCEPT_TAC(CONJ (part 0) (part 1));
        EXISTS_TAC `ty:kexpr` THEN ACCEPT_TAC(CONJ (part 3) (part 4));
        DISCH_THEN(fun kind ->
          MAP_EVERY EXISTS_TAC [`st:kexpr`;`u:klevel`] THEN
          ACCEPT_TAC(CONJ (part 0) (CONJ (part 1) (CONJUNCT1(MP (part 2) kind))))) ])))
      (REWRITE_RULE[SOURCE_SPLIT_GROUP_RUN] group)))''',
             br'''
  REWRITE_TAC[SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;SOURCE_SPLIT_GROUP_RUN;
    SOURCE_CHECK_CONSTANT_RUN;SOURCE_CHECK_VALUE_RUN] THEN MESON_TAC[])'''),
        ],
    ),
    'Source_cached_install_guards': (
        '154ddb127e17adb4f553fac9824d1e88a5a4936db1932b260eed4e8fddd1126a',
        [
            # SOURCE_CACHED_HEADER_REFINEMENT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun find ->
    REWRITE_TAC[SOURCE_CACHED_INSTALL_HEADER;SOURCE_SPLIT_INSTALL_HEADER;find;
      SOURCE_CACHED_PARAMS_DEFINED_SPEC;MATCH_MP SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT find;
      MATCH_MP SOURCE_INDEXED_UNRESOLVED_KIND_EQ find]))''',
             br'''
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_INSTALL_HEADER;SOURCE_SPLIT_INSTALL_HEADER;
    SOURCE_CACHED_PARAMS_DEFINED_SPEC;SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT;SOURCE_INDEXED_UNRESOLVED_KIND_EQ])'''),
            # SOURCE_CACHED_VALUE_REFINEMENT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun find ->
    REWRITE_TAC[SOURCE_CACHED_INSTALL_VALUE;SOURCE_SPLIT_INSTALL_VALUE;find;
      SOURCE_CACHED_PARAMS_DEFINED_SPEC;MATCH_MP SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT find;
      MATCH_MP SOURCE_INDEXED_UNRESOLVED_KIND_EQ find]))''',
             br'''
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_INSTALL_VALUE;SOURCE_SPLIT_INSTALL_VALUE;
    SOURCE_CACHED_PARAMS_DEFINED_SPEC;SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT;SOURCE_INDEXED_UNRESOLVED_KIND_EQ])'''),
            # SOURCE_CACHED_GUARDS_REFINEMENT
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun find ->
    REWRITE_TAC[SOURCE_CACHED_INSTALL_GUARDS;SOURCE_CACHED_FLUSH_RUN;SOURCE_BIND_INR;SND;
      MATCH_MP SOURCE_CACHED_HEADER_REFINEMENT find;
      MATCH_MP SOURCE_CACHED_VALUE_REFINEMENT find]) THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_CACHED_LIFT] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallHeader env cv`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;SND])''',
             br'''
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CACHED_INSTALL_GUARDS;SOURCE_CACHED_FLUSH_RUN;SOURCE_BIND_INR;SND;
    SOURCE_CACHED_HEADER_REFINEMENT;SOURCE_CACHED_VALUE_REFINEMENT] THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_CACHED_LIFT;SOURCE_BIND_SUCCESS] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallHeader env cv`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;SND])'''),
            # SOURCE_CACHED_HEADER_RUN
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let valid,rest = CONJ_PAIR inputs in
    let find,run = CONJ_PAIR rest in
    let pure,next = CONJ_PAIR(REWRITE_RULE[MATCH_MP SOURCE_CACHED_HEADER_REFINEMENT find;
      SOURCE_CACHED_LIFT_RUN] run) in
    let guards = REWRITE_RULE[SOURCE_SPLIT_HEADER_RUN;SOURCE_HAS_FVAR] pure in
    REWRITE_TAC[next;valid;guards;SOURCE_SPLIT_HEADER_RUN;SOURCE_HAS_FVAR] THEN
    MATCH_MP_TAC SOURCE_ZERO_RANGE_SCOPED THEN REWRITE_TAC[guards]))''',
             br'''
  MESON_TAC[SOURCE_CACHED_HEADER_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_HEADER_RUN;
    SOURCE_HAS_FVAR;SOURCE_ZERO_RANGE_SCOPED])'''),
            # SOURCE_CACHED_VALUE_RUN
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let valid,rest = CONJ_PAIR inputs in
    let find,run = CONJ_PAIR rest in
    let pure,next = CONJ_PAIR(REWRITE_RULE[MATCH_MP SOURCE_CACHED_VALUE_REFINEMENT find;
      SOURCE_CACHED_LIFT_RUN] run) in
    let guards = REWRITE_RULE[SOURCE_SPLIT_VALUE_RUN;SOURCE_HAS_FVAR] pure in
    REWRITE_TAC[next;valid;guards;SOURCE_SPLIT_VALUE_RUN;SOURCE_HAS_FVAR] THEN
    MATCH_MP_TAC SOURCE_ZERO_RANGE_SCOPED THEN REWRITE_TAC[guards]))''',
             br'''
  MESON_TAC[SOURCE_CACHED_VALUE_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_VALUE_RUN;
    SOURCE_HAS_FVAR;SOURCE_ZERO_RANGE_SCOPED])'''),
            # SOURCE_CACHED_GUARDS_RUN
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let residue,rest = CONJ_PAIR inputs in
    let find,run = CONJ_PAIR rest in
    let pure,next = CONJ_PAIR(REWRITE_RULE[MATCH_MP SOURCE_CACHED_GUARDS_REFINEMENT find;
      SOURCE_CACHED_LIFT_RUN] run) in
    let guards = REWRITE_RULE[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;
      SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;EXISTS_BOOL_THM;SOURCE_HAS_FVAR] pure in
    REWRITE_TAC[next;guards;MATCH_MP SOURCE_CACHED_FLUSH_OK residue;
      MATCH_MP SOURCE_CACHED_FLUSH_RESIDUE residue;
      SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;SOURCE_HAS_FVAR] THEN
    CONJ_TAC THEN MATCH_MP_TAC SOURCE_ZERO_RANGE_SCOPED THEN REWRITE_TAC[guards]))''',
             br'''
  MESON_TAC[SOURCE_CACHED_GUARDS_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_SPLIT_INSTALL_GUARDS;
    SOURCE_BIND_SUCCESS;SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;SOURCE_HAS_FVAR;
    SOURCE_ZERO_RANGE_SCOPED;SOURCE_CACHED_FLUSH_OK;SOURCE_CACHED_FLUSH_RESIDUE])'''),
        ],
    ),
    'Source_cached_guard_frames': (
        '3092ebc070f875e95184292414827ed363d89f64e7657b7bbc2da7377989d021',
        [
            # SOURCE_CACHED_HEADER_FRAME
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let find,run = CONJ_PAIR inputs in
    let pure = CONJUNCT1(REWRITE_RULE[MATCH_MP SOURCE_CACHED_HEADER_REFINEMENT find;
      SOURCE_CACHED_LIFT_RUN] run) in
    ACCEPT_TAC(MATCH_MP SOURCE_CACHED_PURE_HEADER_FRAME pure)))''',
             br'''
  MESON_TAC[SOURCE_CACHED_HEADER_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_HEADER_FRAME])'''),
            # SOURCE_CACHED_VALUE_FRAME
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let find,run = CONJ_PAIR inputs in
    let pure = CONJUNCT1(REWRITE_RULE[MATCH_MP SOURCE_CACHED_VALUE_REFINEMENT find;
      SOURCE_CACHED_LIFT_RUN] run) in
    ACCEPT_TAC(MATCH_MP SOURCE_CACHED_PURE_VALUE_FRAME pure)))''',
             br'''
  MESON_TAC[SOURCE_CACHED_VALUE_REFINEMENT;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_VALUE_FRAME])'''),
            # SOURCE_CACHED_THEOREM_PHASE_B_FRAME
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_GROUP_RUN] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(fun run -> ACCEPT_TAC(MATCH_MP SOURCE_CACHED_PURE_VALUE_FRAME run)))''',
             br'''
  MESON_TAC[SOURCE_SPLIT_GROUP_RUN;SOURCE_CACHED_PURE_VALUE_FRAME])'''),
            # SOURCE_CACHED_SPLIT_GROUP_INPUT_FRAMES
            (br'''
  REPEAT GEN_TAC THEN ASM_CASES_TAC `kind=SourceSplitThm` THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_GROUP_RUN] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  GEN_TAC THEN CONJ_TAC THEN FIRST
   [FIRST_ASSUM(fun run -> MATCH_ACCEPT_TAC(MATCH_MP SOURCE_CACHED_PURE_HEADER_FRAME run));
    FIRST_ASSUM(fun run -> MATCH_ACCEPT_TAC(MATCH_MP SOURCE_CACHED_PURE_VALUE_FRAME run))])''',
             br'''
  MESON_TAC[SOURCE_SPLIT_GROUP_RUN;SOURCE_CACHED_PURE_HEADER_FRAME;SOURCE_CACHED_PURE_VALUE_FRAME])'''),
        ],
    ),
    'Source_actual_cached_decl_common': (
        '38ddce9d8716b1ebe24b617084271fd93267c20349db014d5dde087c476c423b',
        [
            # SOURCE_ACTUAL_CACHED_CONSTANT_TRACE
            (br'''
  let prefix = [`guardUnit:bool`;`s1:source_cached_state`;`tty:kexpr`;`s2:source_cached_state`] in
  let choose xs = EVERY_TCL (map X_CHOOSE_THEN xs) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_CONSTANT;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_AND_EXISTS_THM;GSYM CONJ_ASSOC])) THEN EQ_TAC THENL
   [DISCH_THEN(choose (prefix @ [`u:klevel`;`finalState:source_cached_state`]) (fun steps ->
      let f = List.nth(CONJUNCTS steps) in
      CONJ_TAC THENL [ACCEPT_TAC(f 3);ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC (prefix @ [`u:klevel`]) THEN
      ACCEPT_TAC(end_itlist CONJ [f 0;f 1;REWRITE_RULE[SYM(f 4)](f 2)])));
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (choose (prefix @ [`u:klevel`]) STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC (prefix @ [`u:klevel`;`next:source_cached_state`]) THEN ASM_REWRITE_TAC[]])''',
             br'''
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_CONSTANT;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[])'''),
            # SOURCE_ACTUAL_CACHED_VALUE_TRACE
            (br'''
  let prefix = [`guardUnit:bool`;`s1:source_cached_state`;`ty:kexpr`;`s2:source_cached_state`] in
  let choose xs = EVERY_TCL (map X_CHOOSE_THEN xs) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_VALUE;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_AND_EXISTS_THM;GSYM CONJ_ASSOC])) THEN EQ_TAC THENL
   [DISCH_THEN(choose (prefix @ [`ok:bool`;`finalState:source_cached_state`]) (fun steps ->
      let f = List.nth(CONJUNCTS steps) in
      CONJ_TAC THENL [ACCEPT_TAC(f 4);ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC prefix THEN
      ACCEPT_TAC(end_itlist CONJ [f 0;f 1;REWRITE_RULE[f 3;SYM(f 5)](f 2)])));
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (choose prefix STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC (prefix @ [`T`;`next:source_cached_state`]) THEN ASM_REWRITE_TAC[]])''',
             br'''
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_VALUE;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN
  MESON_TAC[])'''),
            # SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION
            (br'''
  let join = end_itlist CONJ in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let calls = SPECL [`fuel:num`;`mode:source_mode`] (MATCH_MP SOURCE_ACTUAL_CACHED_KNOT_SIMULATION
      (join [f 0;f 1;f 2;f 3;f 4;f 5])) in
    let result,trace = CONJ_PAIR(GEN_REWRITE_RULE I [SOURCE_ACTUAL_CACHED_CONSTANT_TRACE](f 7)) in
    EVERY_TCL (map X_CHOOSE_THEN
      [`guardUnit:bool`;`s1:source_cached_state`;`tty:kexpr`;`s2:source_cached_state`;`u:klevel`])
      (fun steps ->
        let step = List.nth(CONJUNCTS steps) in
        let guard = List.nth(CONJUNCTS(MATCH_MP SOURCE_CACHED_HEADER_RUN
          (join [f 6;f 4;step 0]))) in
        let frame = SPEC `0` (MATCH_MP SOURCE_CACHED_PURE_HEADER_FRAME (guard 4)) in
        let infer = List.nth(CONJUNCTS(MATCH_MP SOURCE_CACHED_INFER_RUN_LOCAL
          (join [calls;guard 2;frame;step 1]))) in
        let valid,second = CONJ_PAIR(MATCH_MP SOURCE_CACHED_SORT_RUN_LOCAL
          (join [calls;infer 0;infer 1;step 2])) in
        let monotone th = EQT_ELIM(REWRITE_CONV
          [REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
            (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE);
           SOURCE_KNOT_SORT_FAMILY_MONOTONE]
          (lhand(concl(ISPEC (rand(rator(concl th))) SOURCE_FUEL_MONOTONE)))) in
        let common = BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON
          (join [monotone(infer 2);monotone second;infer 2;second])) in
        CONJ_TAC THENL [ACCEPT_TAC result;ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC frame;ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC(guard 4);ALL_TAC] THEN
        REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_CONSTANT_RUN;
          REWRITE_RULE[SOURCE_SPLIT_HEADER_RUN](guard 4)] THEN
        X_CHOOSE_THEN `commonFuel:num` (fun proof ->
          MAP_EVERY EXISTS_TAC [`commonFuel:num`;`tty:kexpr`;`u:klevel`] THEN ACCEPT_TAC proof) common)
      trace))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `guardUnit=T /\ s1=st /\ source_cachedOK mode env s1 /\
   source_splitInstallHeader env cv=INR T /\ source_frame 0(cv_type cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_HEADER_RUN;SOURCE_CACHED_PURE_HEADER_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_frame 0 tty /\
   source_fuelRuns(\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0(cv_type cv))tty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_ensureSort(source_pureKnot mode originalFuel)env 0 tty)u`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0(cv_type cv)`;
    `\originalFuel.source_ensureSort(source_pureKnot mode originalFuel)env 0 tty`;
    `tty:kexpr`;`u:klevel`] SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`0`;`cv_type cv`]
       SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN REWRITE_TAC[SOURCE_CACHED_UNARY_PURE];
      REWRITE_TAC[SOURCE_KNOT_SORT_FAMILY_MONOTONE]];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_CONSTANT_RUN] THEN
    ASM_MESON_TAC[SOURCE_SPLIT_HEADER_RUN]])'''),
            # SOURCE_ACTUAL_CACHED_VALUE_SIMULATION
            (br'''
  let join = end_itlist CONJ in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let calls = SPECL [`fuel:num`;`mode:source_mode`] (MATCH_MP SOURCE_ACTUAL_CACHED_KNOT_SIMULATION
      (join [f 0;f 1;f 2;f 3;f 4;f 5])) in
    let result,trace = CONJ_PAIR(GEN_REWRITE_RULE I [SOURCE_ACTUAL_CACHED_VALUE_TRACE](f 8)) in
    EVERY_TCL (map X_CHOOSE_THEN
      [`guardUnit:bool`;`s1:source_cached_state`;`ty:kexpr`;`s2:source_cached_state`])
      (fun steps ->
        let step = List.nth(CONJUNCTS steps) in
        let guard = List.nth(CONJUNCTS(MATCH_MP SOURCE_CACHED_VALUE_RUN
          (join [f 6;f 4;step 0]))) in
        let frame = SPEC `0` (MATCH_MP SOURCE_CACHED_PURE_VALUE_FRAME (guard 4)) in
        let infer = List.nth(CONJUNCTS(MATCH_MP SOURCE_CACHED_INFER_RUN_LOCAL
          (join [calls;guard 2;frame;step 1]))) in
        let valid,second = CONJ_PAIR(MATCH_MP SOURCE_CACHED_DEFEQ_RUN_LOCAL
          (join [calls;infer 0;infer 1;f 7;step 2])) in
        let monotone th = EQT_ELIM(REWRITE_CONV
          [REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
            (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE);
           SOURCE_KNOT_BINARY_FAMILY_MONOTONE]
          (lhand(concl(ISPEC (rand(rator(concl th))) SOURCE_FUEL_MONOTONE)))) in
        let common = BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON
          (join [monotone(infer 2);monotone second;infer 2;second])) in
        CONJ_TAC THENL [ACCEPT_TAC result;ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC frame;ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC(guard 4);ALL_TAC] THEN
        REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_VALUE_RUN;
          REWRITE_RULE[SOURCE_SPLIT_VALUE_RUN](guard 4)] THEN
        X_CHOOSE_THEN `commonFuel:num` (fun proof ->
          MAP_EVERY EXISTS_TAC [`commonFuel:num`;`ty:kexpr`] THEN ACCEPT_TAC proof) common)
      trace))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_VALUE_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `guardUnit=T /\ s1=st /\ source_cachedOK mode env s1 /\
   source_splitInstallValue env cv value=INR T /\ source_frame 0 value` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_VALUE_RUN;SOURCE_CACHED_PURE_VALUE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_frame 0 ty /\
   source_fuelRuns(\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0 value)ty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 0 ty(cv_type cv))T`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`\originalFuel.source_call_infer(source_pureKnot mode originalFuel)env 0 value`;
    `\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 0 ty(cv_type cv)`;
    `ty:kexpr`;`T`] SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`0`;`value:kexpr`]
       SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN REWRITE_TAC[SOURCE_CACHED_UNARY_PURE];
      MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE]];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_VALUE_RUN] THEN
    ASM_MESON_TAC[SOURCE_SPLIT_VALUE_RUN]])'''),
            # SOURCE_ACTUAL_CACHED_DEFN_CI_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let trace = REWRITE_RULE[SOURCE_ACTUAL_CACHED_CHECK_DEFN_CI;
      SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN](f 8) in
    X_CHOOSE_THEN `unit:bool` (X_CHOOSE_THEN `middle:source_cached_state` (fun steps ->
      let run,pure = CONJ_PAIR steps in
      let tag,state = CONJ_PAIR pure in
      let answer = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_VALUE_SIMULATION
        (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;f 6;f 7;run]))) in
      SUBST1_TAC state THEN
      ACCEPT_TAC(end_itlist CONJ [tag;answer 1;answer 2;answer 4]))) trace))''',
             br'''
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DEFN_CI;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_SIMULATION])'''),
            # SOURCE_ACTUAL_CACHED_OPAQUE_CI_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let trace = REWRITE_RULE[SOURCE_ACTUAL_CACHED_CHECK_OPAQUE_CI;
      SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN](f 8) in
    X_CHOOSE_THEN `unit:bool` (X_CHOOSE_THEN `middle:source_cached_state` (fun steps ->
      let run,pure = CONJ_PAIR steps in
      let tag,state = CONJ_PAIR pure in
      let answer = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_VALUE_SIMULATION
        (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;f 6;f 7;run]))) in
      SUBST1_TAC state THEN
      ACCEPT_TAC(end_itlist CONJ [tag;answer 1;answer 2;answer 4]))) trace))''',
             br'''
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_OPAQUE_CI;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_SIMULATION])'''),
        ],
    ),
    'Source_actual_cached_block_telescope': (
        '5687a6f05144f67ebbba5e42c4e60c62574ff2f6b788d987e46e5c5cbe144c13',
        [
            # SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE
            (br'''
  let bind = W(fun (_,w) ->
    let fuel,call = dest_abs(rand w) in
    let first,k = dest_comb call in
    let a,body = dest_abs k in
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [mk_abs(fuel,rand first);mk_abs(a,mk_abs(fuel,body))] SOURCE_FUEL_MONOTONE_BIND))) in
  let whnf = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoWhnf` SOURCE_KNOT_UNARY_FAMILY_MONOTONE) in
  let enter = REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_TELESCOPE] THEN
    bind THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC whnf;
      X_GEN_TAC `head:kexpr` THEN STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr"))] in
  INDUCT_TAC THENL
   [enter THEN REWRITE_TAC[SOURCE_FAIL;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_MONOTONE_THROW];
    enter THEN REWRITE_TAC[SOURCE_FAIL;SOURCE_FUEL_MONOTONE_THROW] THEN
    bind THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]])''',
             br'''
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_TELESCOPE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    X_GEN_TAC `head:kexpr` THEN STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_MONOTONE_THROW];
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    X_GEN_TAC `head:kexpr` THEN STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;SOURCE_FUEL_MONOTONE_THROW] THEN
    MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]])'''),
            # SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `head:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` MP_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_PURE_RUN;PAIR_EQ] THEN
    DISCH_THEN(fun facts ->
      let f = List.nth(CONJUNCTS facts) in
      ACCEPT_TAC(CONJ (f 1) (REWRITE_RULE[SYM(f 2);SYM(f 3)](f 0))));
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`ESort s`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN]])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `head:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";
     SOURCE_CACHED_PURE_RUN;PAIR_EQ]) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`ESort s`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN]])'''),
            # SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `head:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` MP_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_PURE_RUN;PAIR_EQ;
      SOURCE_CACHED_BIND_RUN;EXISTS_PAIR_THM;FST;SND] THEN
    DISCH_THEN(fun facts ->
      let whnf,tail = CONJ_PAIR facts in
      let dom,body = dest_comb(fst(dest_pair(rand(rand(concl whnf))))) in
      EVERY_TCL (map X_CHOOSE_THEN [`tail:kexpr list`;`sortLevel:klevel`;`out:source_cached_state`])
        (fun steps ->
          let f = List.nth(CONJUNCTS steps) in
          MAP_EVERY EXISTS_TAC [rand dom;body;`middle:source_cached_state`;`tail:kexpr list`] THEN
          ACCEPT_TAC(end_itlist CONJ [whnf;REWRITE_RULE[SYM(f 2);SYM(f 3)](f 0);f 1])) tail);
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`EForall dom body`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
    MAP_EVERY EXISTS_TAC [`(tail,s):kexpr list#klevel`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[FST;SND]])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `head:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;PAIR_EQ]) THEN ASM_MESON_TAC[PAIR];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`EForall dom body`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
    MAP_EVERY EXISTS_TAC [`(tail,s):kexpr list#klevel`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[FST;SND]])'''),
            # SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION
            (br'''
  let join = end_itlist CONJ in
  let calls f = SPECL [`fuel:num`;`mode:source_mode`] (MATCH_MP SOURCE_ACTUAL_CACHED_KNOT_SIMULATION
    (join [f 0;f 1;f 2;f 3;f 4;f 5])) in
  let reduce f run = List.nth(CONJUNCTS(MATCH_MP SOURCE_CACHED_WHNF_RUN_LOCAL
    (join [calls f;f 7;f 6;run]))) in
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
      let f = List.nth(CONJUNCTS inputs) in
      let empty,run = CONJ_PAIR(REWRITE_RULE[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE](f 8)) in
      let whnf = reduce f run in
      REWRITE_TAC[empty;whnf 0;SOURCE_RAW_FIELD_FRAMES;LENGTH;SOURCE_FUEL_RUNS;
        SOURCE_WHNF_TELESCOPE;SOURCE_BIND_SUCCESS] THEN
      X_CHOOSE_THEN `chosen:num` (fun proof ->
        MAP_EVERY EXISTS_TAC [`chosen:num`;`ESort s`] THEN REWRITE_TAC[proof])
        (REWRITE_RULE[SOURCE_FUEL_RUNS](whnf 2)));
    POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
      let f = List.nth(CONJUNCTS inputs) in
      let trace = REWRITE_RULE[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP](f 8) in
      EVERY_TCL (map X_CHOOSE_THEN
        [`dom:kexpr`;`body:kexpr`;`middle:source_cached_state`;`tail:kexpr list`])
        (fun steps ->
          let step = List.nth(CONJUNCTS steps) in
          let whnf = reduce f (step 0) in
          let parts = REWRITE_RULE[SOURCE_FRAME_PI_PARTS](whnf 1) in
          let opened = MATCH_MP SOURCE_FRAME_OPEN parts in
          let rest = List.nth(CONJUNCTS(MATCH_MP ih (join
            [f 0;f 1;f 2;f 3;f 4;f 5;opened;whnf 0;step 1]))) in
          let monotone th = EQT_ELIM(REWRITE_CONV
            [REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
              (SPEC `SourceMemoWhnf` SOURCE_KNOT_UNARY_FAMILY_MONOTONE);
             SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE]
            (lhand(concl(ISPEC (rand(rator(concl th))) SOURCE_FUEL_MONOTONE)))) in
          let common = BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON
            (join [monotone(whnf 2);monotone(rest 3);whnf 2;rest 3])) in
          REWRITE_TAC[step 2;rest 0;rest 1;rest 2;CONJUNCT1 parts;SOURCE_RAW_FIELD_FRAMES;
            LENGTH;SOURCE_FUEL_RUNS;SOURCE_WHNF_TELESCOPE;SOURCE_BIND_SUCCESS] THEN
          X_CHOOSE_THEN `chosen:num` (fun proof ->
            MAP_EVERY EXISTS_TAC [`chosen:num`;`EForall dom body`] THEN REWRITE_TAC[proof;SOURCE_BIND_SUCCESS] THEN
            EXISTS_TAC `(tail,s):kexpr list#klevel` THEN REWRITE_TAC[proof;FST;SND]) common) trace))])''',
             br'''
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d(ESort s) /\
     source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env d e)(ESort s)`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH;SOURCE_FUEL_RUNS;SOURCE_WHNF_TELESCOPE;
      SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame d(EForall dom body) /\
   source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env d e)(EForall dom body)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d dom /\ source_frame(SUC d)(source_inst1(EFVar d dom)0 body)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_rawFieldFrames(SUC d)tail /\ LENGTH tail=n /\
   source_fuelRuns(\f.source_whnfTelescope(source_pureKnot mode f)env(SUC d)n
     (source_inst1(EFVar d dom)0 body))(tail,s)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH] THEN
  SUBGOAL_THEN `?f.source_call_whnf(source_pureKnot mode f)env d e=INR(EForall dom body) /\
   source_whnfTelescope(source_pureKnot mode f)env(SUC d)n
    (source_inst1(EFVar d dom)0 body)=INR(tail,s)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
     SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WHNF_TELESCOPE;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[FST;SND]])'''),
        ],
    ),
    'Source_actual_cached_block_former': (
        'e4f685b8b61c6698c98ab89367021e82062bce5d0b67632b81e17c248393bfca',
        [
            # SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE
            (br'''
  let inferMono = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO) in
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun facts ->
    let le,run = CONJ_PAIR facts in
    let result = MATCH_MP SOURCE_CHECK_CONSTANT_UNIT run in
    let guards = CONJUNCTS(REWRITE_RULE[result;SOURCE_CHECK_CONSTANT_RUN] run) in
    REWRITE_TAC([result;SOURCE_CHECK_CONSTANT_RUN] @ fst(chop_list 7 guards)) THEN
    X_CHOOSE_THEN `tty:kexpr` (X_CHOOSE_THEN `u:klevel` (fun checks ->
      let inferred,sorted = CONJ_PAIR checks in
      MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`] THEN
      ACCEPT_TAC(CONJ (MATCH_MP inferMono (CONJ le inferred))
        (MATCH_MP SOURCE_KNOT_ENSURE_SORT_FUEL_MONO (CONJ le sorted)))))
      (List.nth guards 7)))''',
             br'''
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `value=T` SUBST_ALL_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;
   REWRITE_RULE[SOURCE_CACHED_UNARY_PURE](SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO);
   SOURCE_KNOT_ENSURE_SORT_FUEL_MONO])'''),
            # SOURCE_ORIGINAL_SUM_TELE_FALLBACK
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_TELE] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `pair0:kexpr list#kexpr` SUBST1_TAC)
    (ISPEC `source_stripPis n(cv_type cv0)` (cases "option")) THENL
   [ALL_TAC;
    X_CHOOSE_THEN `ds0:kexpr list` (X_CHOOSE_THEN `body0:kexpr` SUBST1_TAC)
      (ISPEC `pair0:kexpr list#kexpr` PAIR_SURJECTIVE) THEN
    STRUCT_CASES_TAC(ISPEC `body0:kexpr` (cases "kexpr"))] THEN
  REWRITE_TAC[distinctness "option";injectivity "option";PAIR_EQ;
    distinctness "kexpr";injectivity "kexpr";GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;
    UNWIND_THM1;EXISTS_REFL] THEN MESON_TAC[])''',
             br'''
  REPEAT GEN_TAC THEN source_actual_sum_tele_cases_tac THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_SUM_TELE;distinctness "option";injectivity "option";
   distinctness "kexpr";injectivity "kexpr";PAIR_EQ] THEN MESON_TAC[])'''),
            # SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `pair0:kexpr list#kexpr` SUBST1_TAC)
    (ISPEC `source_stripPis n(cv_type cv0)` (cases "option")) THENL
   [ALL_TAC;
    X_CHOOSE_THEN `ds0:kexpr list` (X_CHOOSE_THEN `body0:kexpr` SUBST1_TAC)
      (ISPEC `pair0:kexpr list#kexpr` PAIR_SURJECTIVE) THEN
    STRUCT_CASES_TAC(ISPEC `body0:kexpr` (cases "kexpr"))] THEN
  REWRITE_TAC[SOURCE_CACHED_PURE_RUN;distinctness "option";injectivity "option";PAIR_EQ;
    distinctness "kexpr";injectivity "kexpr";GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;
    UNWIND_THM1;EXISTS_REFL] THEN MESON_TAC[])''',
             br'''
  REPEAT GEN_TAC THEN source_actual_sum_tele_cases_tac THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE;SOURCE_CACHED_PURE_RUN;
   distinctness "option";injectivity "option";distinctness "kexpr";injectivity "kexpr";PAIR_EQ] THEN
  MESON_TAC[])'''),
            # SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION
            (br'''
  let join = end_itlist CONJ in
  let commonFuel first second =
    let monotone run = EQT_ELIM(REWRITE_CONV
      [SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE]
      (lhand(concl(ISPEC (rand(rator(concl run))) SOURCE_FUEL_MONOTONE)))) in
    BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON
      (join [monotone first;monotone second;first;second])) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let scopes = [f 0;f 1;f 2;f 3;f 4;f 5] in
    let trace = REWRITE_RULE[SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE;LET_DEF;LET_END_DEF;
      SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;EXISTS_PAIR_THM;FST;SND;
      RIGHT_AND_EXISTS_THM;GSYM CONJ_ASSOC](f 8) in
    EVERY_TCL (map X_CHOOSE_THEN [`ds:kexpr list`;`s:klevel`;`middle:source_cached_state`;
      `unit:bool`;`out:source_cached_state`]) (fun steps ->
        let step = List.nth(CONJUNCTS steps) in
        let tele = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION
          (join (scopes @ [f 6;f 7;step 0])))) in
        let check = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION
          (join (scopes @ [tele 0;step 1])))) in
        REWRITE_TAC[step 2;step 3;check 1;check 2;FST] THEN
        X_CHOOSE_THEN `chosen:num` (fun proof ->
          MAP_EVERY EXISTS_TAC [`chosen:num`;`ds:kexpr list`;`s:klevel`] THEN
          REWRITE_TAC[proof]) (commonFuel (tele 3) (check 4))) trace))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ds s middle unit.
   source_actualCachedWhnfTelescope n fuel mode fe 0(cv_type cv0)st=INR((ds,s),middle) /\
   source_actualCachedCheckConstant fuel mode exclusive key fe
    (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))middle=INR(unit,next) /\
   q=(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)),s)`
   (X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `s:klevel`
    (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `unit:bool` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE;LET_DEF;LET_END_DEF;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0))(ds,s)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_frame 0(cv_type(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)env
    (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s))))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST] THEN
  SUBGOAL_THEN `?f.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0)=INR(ds,s) /\
   source_checkConstantVal(source_pureKnot mode f)env
    (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))=INR T`
   (X_CHOOSE_TAC `f:num`) THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE;SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE];
    MAP_EVERY EXISTS_TAC [`f:num`;`ds:kexpr list`;`s:klevel`] THEN ASM_REWRITE_TAC[]])'''),
            # SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    DISJ_CASES_THEN2
      (X_CHOOSE_THEN `ds:kexpr list` (X_CHOOSE_THEN `s:klevel` (fun facts ->
        let fast = List.nth(CONJUNCTS facts) in
        REWRITE_TAC[fast 1;fast 2;f 6;f 7;FST;SOURCE_FUEL_RUNS] THEN
        EXISTS_TAC `0` THEN REWRITE_TAC[MATCH_MP SOURCE_SUM_TELE_SYNTACTIC (fast 0)])))
      (fun facts ->
        let missing,run = CONJ_PAIR facts in
        let normalized = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION
          (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;f 6;f 7;run]))) in
        REWRITE_TAC[normalized 0;normalized 1;SOURCE_FUEL_RUNS] THEN
        EVERY_TCL (map X_CHOOSE_THEN [`chosen:num`;`ds:kexpr list`;`s:klevel`])
          (fun proof ->
            EXISTS_TAC `chosen:num` THEN
            REWRITE_TAC[MATCH_MP SOURCE_ORIGINAL_SUM_TELE_FALLBACK missing;
              proof;SOURCE_BIND_INR;FST;SND;LET_DEF;LET_END_DEF]) (normalized 2))
      (REWRITE_RULE[SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE](f 8))))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[FST;SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_SUM_TELE_SYNTACTIC];
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
     ?f ds s.source_whnfTelescope(source_pureKnot mode f)env 0 n(cv_type cv0)=INR(ds,s) /\
      source_checkConstantVal(source_pureKnot mode f)env
       (MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)))=INR T /\
      q=(MK_constant_val(cv_name cv)(cv_lparams cv)(source_closeTelescope ds 0(ESort s)),s)`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_SIMULATION];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `f:num` THEN
    ASM_SIMP_TAC[SOURCE_ORIGINAL_SUM_TELE_FALLBACK;SOURCE_BIND_INR;FST;SND;LET_DEF;LET_END_DEF]])'''),
            # SOURCE_ORIGINAL_SUM_TELE_MONOTONE
            (br'''
  let bind = W(fun (_,w) ->
    let fuel,call = dest_abs(rand w) in
    let first,k = dest_comb call in
    let a,body = dest_abs k in
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [mk_abs(fuel,rand first);mk_abs(a,mk_abs(fuel,body))] SOURCE_FUEL_MONOTONE_BIND))) in
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ds s.source_stripPis n(cv_type cv0)=SOME(ds,ESort s)` THENL
   [POP_ASSUM(X_CHOOSE_THEN `ds:kexpr list` (X_CHOOSE_THEN `s:klevel` (fun hit ->
      REWRITE_TAC[MATCH_MP SOURCE_SUM_TELE_SYNTACTIC hit;SOURCE_FUEL_MONOTONE_PURE])));
    POP_ASSUM(fun missing -> REWRITE_TAC[MATCH_MP SOURCE_ORIGINAL_SUM_TELE_FALLBACK missing;
      LET_DEF;LET_END_DEF]) THEN
    bind THEN REWRITE_TAC[SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE] THEN GEN_TAC THEN
    bind THEN REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]])''',
             br'''
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ds s.source_stripPis n(cv_type cv0)=SOME(ds,ESort s)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `s:klevel` ASSUME_TAC)) THEN
    ASM_SIMP_TAC[SOURCE_SUM_TELE_SYNTACTIC;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ORIGINAL_SUM_TELE_FALLBACK;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_PURE])'''),
            # SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION
            (br'''
  let join = end_itlist CONJ in
  let commonFuel first second =
    let monotone run = EQT_ELIM(REWRITE_CONV
      [SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_ORIGINAL_SUM_TELE_MONOTONE]
      (lhand(concl(ISPEC (rand(rator(concl run))) SOURCE_FUEL_MONOTONE)))) in
    BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON
      (join [monotone first;monotone second;first;second])) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let scopes = [f 0;f 1;f 2;f 3;f 4;f 5] in
    let trace = REWRITE_RULE[SOURCE_ACTUAL_CACHED_BLOCK_TELE;SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN;
      SOURCE_UNWRAP_RUN;RIGHT_AND_EXISTS_THM;GSYM CONJ_ASSOC](f 7) in
    EVERY_TCL (map X_CHOOSE_THEN
      [`unit:bool`;`middle:source_cached_state`;`pair0:constant_val#klevel`;
       `out:source_cached_state`;`stripped:kexpr list#kexpr`;`afterLift:source_cached_state`;
       `unused:bool`;`afterGuard:source_cached_state`])
      (fun steps ->
        let step = List.nth(CONJUNCTS steps) in
        let check = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION
          (join (scopes @ [f 6;step 0])))) in
        let tele = List.nth(CONJUNCTS(MATCH_MP SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION
          (join (scopes @ [check 2;check 1;step 1])))) in
        REWRITE_TAC[step 7;step 8;step 6;step 3;tele 0;tele 1;SOURCE_FUEL_RUNS;
          SOURCE_BLOCK_TELE_RUN] THEN
        X_CHOOSE_THEN `chosen:num` (fun proof ->
          EXISTS_TAC `chosen:num` THEN REWRITE_TAC[proof] THEN
          EXISTS_TAC `FST(stripped:kexpr list#kexpr)` THEN
          REWRITE_TAC[step 2;SYM(step 4);PAIR]) (commonFuel (check 4) (tele 2))) trace))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?unit middle ds.
   source_actualCachedCheckConstant fuel mode exclusive key fe(source_ms_cvT ms)st=INR(unit,middle) /\
   source_actualCachedSumTele fuel mode exclusive key fe(source_ms_cvT ms)
     (np+source_ms_nIdx ms)(source_ms_cvT ms)middle=INR(q,next) /\
   source_stripPis(np+source_ms_nIdx ms)(cv_type(FST q))=SOME(ds,ESort(SND q))`
   (X_CHOOSE_THEN `unit:bool`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN;
     SOURCE_UNWRAP_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame 0(cv_type(source_ms_cvT ms)) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)env(source_ms_cvT ms))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkSumTele(source_pureKnot mode f)env(source_ms_cvT ms)
    (np+source_ms_nIdx ms)(source_ms_cvT ms))q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_checkConstantVal(source_pureKnot mode f)env(source_ms_cvT ms)=INR T /\
   source_checkSumTele(source_pureKnot mode f)env(source_ms_cvT ms)
    (np+source_ms_nIdx ms)(source_ms_cvT ms)=INR q` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE;SOURCE_ORIGINAL_SUM_TELE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BLOCK_TELE_RUN] THEN ASM_MESON_TAC[]])'''),
        ],
    ),
    'Source_open_field_frames': (
        '838ed7b1fbb078ade77873d82f52d737277c40a79c7ec1bc06861093fe40c804',
        [
            # SOURCE_OPEN_FIELD_FRAMES
            (br'''
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN
    DISCH_THEN(fun facts ->
      let f = List.nth(CONJUNCTS facts) in
      REWRITE_TAC[SYM(f 1);SYM(f 2);f 0;MAP;SOURCE_RAW_FIELD_FRAMES]);
    POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
      DISCH_THEN(fun inputs ->
        let frame,run = CONJ_PAIR inputs in
        EVERY_TCL (map X_CHOOSE_THEN [`dom:kexpr`;`cod:kexpr`;`tail:kexpr list`])
          (fun facts ->
            let f = List.nth(CONJUNCTS facts) in
            let parts = REWRITE_RULE[f 0;SOURCE_FRAME_PI_PARTS] frame in
            let opened = MATCH_MP SOURCE_FRAME_OPEN parts in
            let rest = MATCH_MP ih (CONJ opened (f 2)) in
            REWRITE_TAC[f 1;MAP;SOURCE_FVAR_TYPE;SOURCE_RAW_FIELD_FRAMES;CONJUNCT1 parts;
              ADD_CLAUSES;REWRITE_RULE[ADD_CLAUSES] rest]) run))])''',
             br'''
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN
    MESON_TAC[MAP;SOURCE_RAW_FIELD_FRAMES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame(SUC d)(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
      MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_RAW_FIELD_FRAMES;ADD_CLAUSES] THEN ASM_MESON_TAC[ADD_CLAUSES])'''),
        ],
    ),
    'Source_prefix_entries': (
        '681a5f44a6a0990236ed88d18ae6d2b84a3e4d714f94aaa39820906a4ed3586a',
        [
            # SOURCE_PREFIX_BINDERS_RUN
            (br'''
  REWRITE_TAC[SOURCE_PREFIX_BINDERS;GSYM SOURCE_PREFIX_SLOT_TYPE;ETA_AX] THEN
  REWRITE_TAC[SOURCE_OPTION_BIND_SOME;injectivity "option"] THEN MESON_TAC[])''',
             br'''
  REWRITE_TAC[SOURCE_PREFIX_BINDERS;GSYM SOURCE_PREFIX_SLOT_TYPE;ETA_AX;SOURCE_OPTION_BIND_SOME;injectivity "option"] THEN MESON_TAC[])'''),
            # SOURCE_PREFIX_BINDERS_LENGTH
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:kexpr list` (fun facts ->
    let run,shape = CONJ_PAIR facts in
    REWRITE_TAC[shape;LENGTH_APPEND;LENGTH_MAP;MATCH_MP SOURCE_OPTION_MAPM_LENGTH run;
      LENGTH_LIST_OF_SEQ])))''',
             br'''
  REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ])'''),
            # SOURCE_PREFIX_BINDER_ENTRY
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN
  DISCH_THEN(fun inputs ->
    let trace,bound = CONJ_PAIR inputs in
    X_CHOOSE_THEN `bs:kexpr list` (fun facts ->
      let run,shape = CONJ_PAIR facts in
      let entry = ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_genSlots g))`;
        `source_prefixSlotType g`;`bs:kexpr list`;`s:num`] SOURCE_OPTION_MAPM_EL in
      let found = MP (REWRITE_RULE[LENGTH_LIST_OF_SEQ] entry) (CONJ run bound) in
      REWRITE_TAC[shape;EL_APPEND;LENGTH_MAP;REWRITE_RULE[GSYM NOT_LT] LE_ADD;ADD_SUB2] THEN
      ACCEPT_TAC(SIMP_RULE[bound;EL_LIST_OF_SEQ] found)) trace))''',
             br'''
  REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_genSlots g))`;`source_prefixSlotType g`;`bs:kexpr list`;`s:num`]SOURCE_OPTION_MAPM_EL) THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ;EL_APPEND;LENGTH_MAP;NOT_LT;LE_ADD;ADD_SUB2] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_LT;LE_ADD])'''),
            # SOURCE_PREFIX_MINOR_ENTRY
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun facts ->
    let f = List.nth(CONJUNCTS facts) in
    let entry = MATCH_MP SOURCE_PREFIX_BINDER_ENTRY (CONJ (f 0) (f 1)) in
    ACCEPT_TAC(REWRITE_RULE[SOURCE_PREFIX_SLOT_TYPE;LET_DEF;LET_END_DEF;
      f 2;SOURCE_OPTION_BIND_SOME] entry)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`]SOURCE_PREFIX_BINDER_ENTRY) THEN
  ASM_REWRITE_TAC[SOURCE_PREFIX_SLOT_TYPE;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME])'''),
        ],
    ),
    'Source_prefix_membership': (
        'dba6cd12ee71ec08acb235222f65213b443ffb39e5943af41f7754c47a33b496',
        [
            # SOURCE_SPINE_FIT_ENTRY
            (br'''
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LT];
    POP_ASSUM(fun ih ->
      REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
      REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
      STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
      REWRITE_TAC[EL;HD;TL;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;LENGTH;LT_SUC] THENL
       [DISCH_THEN(ACCEPT_TAC o hd o CONJUNCTS);
        DISCH_THEN(fun facts ->
          let f = List.nth(CONJUNCTS facts) in
          ACCEPT_TAC(MATCH_MP ih (CONJ (f 1) (f 2))))])])''',
             br'''
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[EL;HD;TL;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;LENGTH;LT_SUC] THEN
  ASM_MESON_TAC[])'''),
            # SOURCE_RAW_PREFIX_ENTRY
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun facts ->
    let fit,bound = CONJ_PAIR facts in
    let entry = REWRITE_RULE[SOURCE_NTH_OPTION;SOURCE_READ_FIELDS_LENGTH;bound;
      ADD_CLAUSES;injectivity "option"]
      (SPECL [`pre:kexpr list`;`0`;`i:num`;`EL i(pre:kexpr list)`] SOURCE_READ_FIELDS_NTH) in
    let inside = EQT_ELIM(REWRITE_CONV [SOURCE_READ_FIELDS_LENGTH;bound]
      `i < LENGTH(source_readFields 0 pre)`) in
    ACCEPT_TAC(REWRITE_RULE[entry](MATCH_MP SOURCE_SPINE_FIT_ENTRY (CONJ fit inside)))))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EL i(source_readFields 0 pre)=source_readAt i(EL i pre)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`pre:kexpr list`;`0`;`i:num`;`EL i(pre:kexpr list)`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_READ_FIELDS_LENGTH;ADD_CLAUSES;injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields 0 pre`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`xs:V list`;`i:num`]SOURCE_SPINE_FIT_ENTRY) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH])'''),
            # SOURCE_PREFIX_MINOR_MEMBERSHIP
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun facts ->
    let f = List.nth(CONJUNCTS facts) in
    let entry = MATCH_MP SOURCE_PREFIX_MINOR_ENTRY (end_itlist CONJ [f 0;f 1;f 3]) in
    let len = MATCH_MP SOURCE_PREFIX_BINDERS_LENGTH (f 0) in
    let bound = EQT_ELIM(REWRITE_CONV [len;f 2;LT_ADD_LCANCEL;f 1]
      `source_genNumParams g + s < LENGTH(pre:kexpr list)`) in
    let member = MATCH_MP SOURCE_RAW_PREFIX_ENTRY (CONJ (f 4) bound) in
    X_CHOOSE_THEN `x:source_class_ctor` (fun pair ->
      MAP_EVERY EXISTS_TAC [`x:source_class_ctor`;`EL(source_genNumParams g+s)(pre:kexpr list)`] THEN
      ACCEPT_TAC(end_itlist CONJ (CONJUNCTS(REWRITE_RULE[f 2] pair) @ [member]))) entry))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_PREFIX_MINOR_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`x:source_class_ctor`;`EL(source_genNumParams g+s)(pre:kexpr list)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RAW_PREFIX_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL])'''),
        ],
    ),
    'Source_prefix_weakening': (
        'a2fbf8733a7b5cf9e9dfc80f7c1621bbaa80c84c4652363c93ff1b3ba60082bf',
        [
            # SOURCE_RAW_FIELD_FRAME_ENTRY
            (br'''
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC)
      (SPEC `i:num` num_CASES) THEN
    REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH;LT_0;LT_SUC;EL;HD;TL;ADD_CLAUSES] THENL
     [DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      DISCH_THEN(fun inputs ->
        ACCEPT_TAC(REWRITE_RULE[ADD_CLAUSES]
          (MP (SPECL[`SUC d`;`j:num`] ih)
              (CONJ (CONJUNCT2(CONJUNCT1 inputs)) (CONJUNCT2 inputs)))))]))''',
             br'''
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH;LT_SUC;EL;HD;TL;ADD_CLAUSES] THENL [MESON_TAC[];STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`n:num`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]])'''),
            # SOURCE_PREFIX_READING_WEAKEN
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_take i(xs:V list))=i` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `i+LENGTH(source_drop i(xs:V list))=LENGTH xs` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:V list->num`(ISPECL[`xs:V list`;`i:num`]SOURCE_TAKE_DROP)) THEN ASM_REWRITE_TAC[LENGTH_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`ty:kexpr`;`source_drop i(xs:V list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues(source_take i(xs:V list))rho`]SOURCE_HOLE_LIFT_READ) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND;SOURCE_TAKE_DROP])''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_take i(xs:V list))=i` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TAKE_LENGTH_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `i+LENGTH(source_drop i(xs:V list))=LENGTH xs` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:V list->num`(ISPECL[`xs:V list`;`i:num`]SOURCE_TAKE_DROP)) THEN ASM_REWRITE_TAC[LENGTH_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`ty:kexpr`;`source_drop i(xs:V list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues(source_take i(xs:V list))rho`]SOURCE_HOLE_LIFT_READ) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND;SOURCE_TAKE_DROP])'''),
            # SOURCE_FULL_PREFIX_ENTRY
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame i(EL i pre)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`pre:kexpr list`;`0`;`i:num`]SOURCE_RAW_FIELD_FRAME_ENTRY) THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun fit -> ACCEPT_TAC(REWRITE_RULE[SOURCE_READ_FIELDS_LENGTH]
      (MATCH_MP SOURCE_SPINE_FIT_LENGTH fit)));ALL_TAC] THEN
  MP_TAC(SPECL[`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`i:num`;`EL i(pre:kexpr list)`]
    SOURCE_PREFIX_READING_WEAKEN) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SOURCE_RAW_PREFIX_ENTRY THEN ASM_REWRITE_TAC[])''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame i(EL i pre)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`pre:kexpr list`;`0`;`i:num`]SOURCE_RAW_FIELD_FRAME_ENTRY) THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`i:num`;`EL i(pre:kexpr list)`]
    SOURCE_PREFIX_READING_WEAKEN) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[LT_IMP_LE];DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SOURCE_RAW_PREFIX_ENTRY THEN ASM_REWRITE_TAC[])'''),
        ],
    ),
    'Source_actual_cached_former_batch': (
        '1ae7cd230dbc8d4d776c1a9717c77c208b976642e288aa6d899cbd9984546d39',
        [
            # SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE
            (br'''
  let bind = W(fun (_,w) ->
    let fuel,call = dest_abs(rand w) in
    let first,k = dest_comb call in
    let a,body = dest_abs k in
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [mk_abs(fuel,rand first);mk_abs(a,mk_abs(fuel,body))] SOURCE_FUEL_MONOTONE_BIND))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELE] THEN
  bind THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE] THEN TRY GEN_TAC THEN
  bind THEN
  REWRITE_TAC[SOURCE_ORIGINAL_SUM_TELE_MONOTONE] THEN TRY GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CONSTANT_FAMILY_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_SUM_TELE_MONOTONE] THEN GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE])'''),
            # SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE
            (br'''
  let bind = W(fun (_,w) ->
    let fuel,call = dest_abs(rand w) in
    let first,k = dest_comb call in
    let a,body = dest_abs k in
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [mk_abs(fuel,rand first);mk_abs(a,mk_abs(fuel,body))] SOURCE_FUEL_MONOTONE_BIND))) in
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES] THEN bind THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE] THEN TRY GEN_TAC THEN
  bind THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE])''',
             br'''
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE])'''),
            # SOURCE_ACTUAL_CACHED_BLOCK_TELES_SIMULATION
            (br'''
  let peel witness state action =
    X_CHOOSE_THEN witness (X_CHOOSE_THEN state (fun both ->
      let first,rest=CONJ_PAIR both in action first rest)) in
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_FUEL_RUNS_PURE;ALL];
    ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f=List.nth(CONJUNCTS inputs) in
    let simulate th st run = MATCH_MP th
      (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;st;run]) in
    let steps=REWRITE_RULE[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_BIND_RUN] (f 7) in
    peel `q:constant_val#klevel` `middle:source_cached_state` (fun head more ->
    peel `rest:(constant_val#klevel)list` `ending:source_cached_state` (fun tail finish ->
      let middle,first=CONJ_PAIR(simulate SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION (f 6) head) in
      let ending,last=CONJ_PAIR(simulate ih middle tail) in
      let frame,one=CONJ_PAIR first and frames,others=CONJ_PAIR last in
      let hs=SPECL[`mode:source_mode`;`env:kenv`;`np:num`;`h:source_member_shape`]
        SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE in
      let ts=SPECL[`t:source_member_shape list`;`mode:source_mode`;`env:kenv`;`np:num`]
        SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE in
      let common=BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON (end_itlist CONJ [hs;ts;one;others])) in
      REWRITE_TAC[REWRITE_RULE[SOURCE_CACHED_PURE_RUN] finish;ending;frame;frames;ALL;SOURCE_FUEL_RUNS] THEN
      X_CHOOSE_THEN `common:num` (fun runs ->
        EXISTS_TAC `common:num` THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS] THEN
        EXISTS_TAC `q:constant_val#klevel` THEN REWRITE_TAC[runs] THEN
        EXISTS_TAC `rest:(constant_val#klevel)list` THEN REWRITE_TAC[runs]) common)
      more) steps)))''',
             br'''
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_PURE_RUN;
     SOURCE_CHECK_BLOCK_TELES;SOURCE_FUEL_RUNS_PURE;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q rest middle.
   source_actualCachedBlockTele fuel mode exclusive key fe np h st=INR(q,middle) /\
   source_actualCachedBlockTeles t fuel mode exclusive key fe np middle=INR(rest,next) /\ qs=CONS q rest`
   (X_CHOOSE_THEN `q:constant_val#klevel`(X_CHOOSE_THEN `rest:(constant_val#klevel)list`
    (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkBlockTele(source_pureKnot mode f)env np h)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ ALL(\q.source_frame 0(cv_type(FST q)))rest /\
   source_fuelRuns(\f.source_checkBlockTeles(source_pureKnot mode f)env np t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN
  SUBGOAL_THEN `?f.source_checkBlockTele(source_pureKnot mode f)env np h=INR q /\
   source_checkBlockTeles(source_pureKnot mode f)env np t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE;SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]])'''),
            # SOURCE_ORIGINAL_DOMS_AT_MONOTONE
            (br'''
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_DOMS_AT] THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  GEN_TAC THEN BETA_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN ASM_REWRITE_TAC[])''',
             br'''
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_DOMS_AT] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN ASM_REWRITE_TAC[])'''),
            # SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION
            (br'''
  let peel witness state action =
    X_CHOOSE_THEN witness (X_CHOOSE_THEN state (fun both ->
      let first,rest=CONJ_PAIR both in action first rest)) in
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_FUEL_RUNS_PURE];
    ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f=List.nth(CONJUNCTS inputs) in
    let scope=[f 0;f 1;f 2;f 3;f 4;f 5] in
    let steps=REWRITE_RULE[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_CACHED_BIND_RUN] (f 9) in
    let lift th=CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN] th) in
    peel `a:kexpr` `sa:source_cached_state` (fun get_a after_a ->
    peel `b:kexpr` `sb:source_cached_state` (fun get_b after_b ->
    peel `ok:bool` `middle:source_cached_state` (fun compare after_test ->
    peel `ignored:bool` `sg:source_cached_state` (fun guard tail ->
      let at_a,sa=lift get_a and at_b,sb=lift get_b in
      let passed,post=CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_REQUIRE_RUN] guard) in
      let equality=REWRITE_RULE[sa;sb;passed] compare in
      let bound_a,entry_a=CONJ_PAIR(REWRITE_RULE[SOURCE_NTH_OPTION_RUN] at_a) in
      let bound_b,entry_b=CONJ_PAIR(REWRITE_RULE[SOURCE_NTH_OPTION_RUN] at_b) in
      let mapped=REWRITE_RULE[LENGTH_MAP](SPECL
        [`MAP source_fvarTypeD (fvs:kexpr list)`;`off:num`;`n:num`] SOURCE_RAW_FIELD_FRAME_ENTRY) in
      let elmap=MATCH_MP (ISPECL [`source_fvarTypeD`;`n:num`;`fvs:kexpr list`] EL_MAP) bound_a in
      let fa=REWRITE_RULE[elmap;entry_a] (MP mapped (CONJ (f 6) bound_a)) in
      let fb=REWRITE_RULE[entry_b] (MATCH_MP SOURCE_RAW_FIELD_FRAME_ENTRY (CONJ (f 7) bound_b)) in
      let knot=SPECL [`fuel:num`;`mode:source_mode`]
        (MATCH_MP SOURCE_ACTUAL_CACHED_KNOT_SIMULATION (end_itlist CONJ scope)) in
      let middle,one=CONJ_PAIR(MATCH_MP SOURCE_CACHED_DEFEQ_RUN_LOCAL
        (end_itlist CONJ [knot;f 8;fa;fb;equality])) in
      let rest=MATCH_MP ih (end_itlist CONJ
        (scope @ [f 6;f 7;middle;REWRITE_RULE[CONJUNCT2 post] tail])) in
      let unit_ok,next_ok=CONJ_PAIR rest in
      let valid,others=CONJ_PAIR next_ok in
      let hs=CONJUNCT1(SPECL [`mode:source_mode`;`env:kenv`;`off+n`;`source_fvarTypeD a`;`b:kexpr`]
        SOURCE_KNOT_BINARY_FAMILY_MONOTONE) in
      let ts=SPECL [`n:num`;`mode:source_mode`;`env:kenv`;`kind:source_error_kind`;`off:num`;
        `fvs:kexpr list`;`doms:kexpr list`] SOURCE_ORIGINAL_DOMS_AT_MONOTONE in
      let common=BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON (end_itlist CONJ [hs;ts;one;others])) in
      CONJ_TAC THENL [ACCEPT_TAC unit_ok;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
      X_CHOOSE_THEN `common:num` (fun runs ->
        EXISTS_TAC `common:num` THEN REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_BIND_SUCCESS] THEN
        EXISTS_TAC `a:kexpr` THEN REWRITE_TAC[SOURCE_UNWRAP_RUN;at_a] THEN
        EXISTS_TAC `b:kexpr` THEN REWRITE_TAC[SOURCE_UNWRAP_RUN;at_b] THEN
        EXISTS_TAC `T` THEN REWRITE_TAC[runs] THEN
        EXISTS_TAC `T` THEN REWRITE_TAC[SOURCE_GUARD_RUN;runs]) common)
      after_test) after_b) after_a) steps)))''',
             br'''
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_CACHED_PURE_RUN;
      SOURCE_CHECK_DOMS_AT;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a b middle.source_nthOption fvs n=SOME a /\ source_nthOption doms n=SOME b /\
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)(off+n)(source_fvarTypeD a)b st=INR(T,middle) /\
   source_actualCachedDomsAt n fuel mode fe kind off fvs doms middle=INR(unit,next)`
   (X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `b:kexpr`
    (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_REQUIRE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(off+n)(source_fvarTypeD a) /\ source_frame(off+n)b`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAME_ENTRY;SOURCE_NTH_OPTION_RUN;LENGTH_MAP;EL_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_call_defeq(source_pureKnot mode f)env(off+n)(source_fvarTypeD a)b)T`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\ source_fuelRuns
   (\f.source_checkDomsAt(source_pureKnot mode f)env kind off fvs doms n)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_call_defeq(source_pureKnot mode f)env(off+n)(source_fvarTypeD a)b=INR T /\
   source_checkDomsAt(source_pureKnot mode f)env kind off fvs doms n=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_ORIGINAL_DOMS_AT_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_DOMS_AT;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN ASM_MESON_TAC[]])'''),
            # SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE
            (br'''
  let bind = W(fun (_,w) ->
    let fuel,call = dest_abs(rand w) in
    let first,k = dest_comb call in
    let a,body = dest_abs k in
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [mk_abs(fuel,rand first);mk_abs(a,mk_abs(fuel,body))] SOURCE_FUEL_MONOTONE_BIND))) in
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE] THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  bind THEN
  REWRITE_TAC[SOURCE_ORIGINAL_DOMS_AT_MONOTONE] THEN TRY GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN
  source_actual_constant_fuel_bind_tac THEN BETA_TAC THEN ASM_REWRITE_TAC[])''',
             br'''
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_DOMS_AT_MONOTONE] THEN GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN ASM_REWRITE_TAC[])'''),
            # SOURCE_ACTUAL_CACHED_BLOCK_AGREE_SIMULATION
            (br'''
  let peel witness state action =
    X_CHOOSE_THEN witness (X_CHOOSE_THEN state (fun both ->
      let first,rest=CONJ_PAIR both in action first rest)) in
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;SOURCE_FUEL_RUNS_PURE];
    ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f=List.nth(CONJUNCTS inputs) in
    let scope=[f 0;f 1;f 2;f 3;f 4;f 5] in
    let head,frames=CONJ_PAIR(REWRITE_RULE[ALL] (f 7)) in
    let steps=REWRITE_RULE[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_CACHED_BIND_RUN] (f 9) in
    let lift th=CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN] th) in
    let require th=
      let condition,post=CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_REQUIRE_RUN] th) in
      condition,CONJUNCT2 post in
    let opened cv pair frame result =
      let rule=SPECL [`np:num`;cv;`0`;mk_comb(`FST:(kexpr list#kexpr)->kexpr list`,pair);
        mk_comb(`SND:(kexpr list#kexpr)->kexpr`,pair)] SOURCE_OPEN_FIELD_FRAMES in
      CONJUNCT1(MP (REWRITE_RULE[PAIR] rule) (CONJ frame result)) in
    peel `tq0:kexpr list#kexpr` `s0a:source_cached_state` (fun open0 after0 ->
    peel `tq:kexpr list#kexpr` `s1a:source_cached_state` (fun open1 after1 ->
    peel `length_ok:bool` `s2a:source_cached_state` (fun guard after_length ->
    peel `domains_ok:bool` `middle:source_cached_state` (fun domains after_domains ->
    peel `eq:bool` `s3a:source_cached_state` (fun level after_level ->
    peel `passed:bool` `s4a:source_cached_state` (fun checked tail ->
      let result0,sa=lift open0 and result1,sb=lift open1 in
      let length_ok,sc=require guard and eq,se=require checked in
      let level_run,sd=lift level in
      let level_true=REWRITE_RULE[eq;SOURCE_LIFT_FUELED_TRUE] level_run in
      let first=opened `cv_type cv0` `tq0:kexpr list#kexpr` (f 6) result0 in
      let second=opened `cv_type(FST(h:constant_val#klevel))` `tq:kexpr list#kexpr` head result1 in
      let dom=MATCH_MP SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION
        (end_itlist CONJ (scope @ [second;first;f 8;REWRITE_RULE[sa;sb;sc] domains])) in
      let middle,one=CONJ_PAIR(CONJUNCT2 dom) in
      let rest=MATCH_MP ih (end_itlist CONJ
        (scope @ [f 6;frames;middle;REWRITE_RULE[sd;se] tail])) in
      let unit_ok,next_ok=CONJ_PAIR rest in
      let valid,others=CONJ_PAIR next_ok in
      let hs=SPECL [`np:num`;`mode:source_mode`;`env:kenv`;`SourceInvalid`;`0`;
        `FST(tq:kexpr list#kexpr)`;`MAP source_fvarTypeD(FST(tq0:kexpr list#kexpr))`]
        SOURCE_ORIGINAL_DOMS_AT_MONOTONE in
      let ts=SPECL [`t:(constant_val#klevel)list`;`mode:source_mode`;`env:kenv`;`np:num`;
        `cv0:constant_val`;`s0:klevel`] SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE in
      let common=BETA_RULE(MATCH_MP SOURCE_FUEL_RUNS_COMMON (end_itlist CONJ [hs;ts;one;others])) in
      CONJ_TAC THENL [ACCEPT_TAC unit_ok;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
      X_CHOOSE_THEN `common:num` (fun runs ->
        EXISTS_TAC `common:num` THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;SOURCE_BIND_SUCCESS] THEN
        EXISTS_TAC `tq0:kexpr list#kexpr` THEN REWRITE_TAC[SOURCE_UNWRAP_RUN;result0] THEN
        EXISTS_TAC `tq:kexpr list#kexpr` THEN REWRITE_TAC[SOURCE_UNWRAP_RUN;result1] THEN
        EXISTS_TAC `T` THEN REWRITE_TAC[SOURCE_GUARD_RUN;length_ok] THEN
        EXISTS_TAC `T` THEN REWRITE_TAC[runs] THEN
        EXISTS_TAC `T` THEN REWRITE_TAC[SOURCE_LIFT_FUELED_TRUE;level_true] THEN
        EXISTS_TAC `T` THEN REWRITE_TAC[SOURCE_GUARD_RUN;runs]) common)
      after_level) after_domains) after_length) after1) after0) steps)))''',
             br'''
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_CACHED_PURE_RUN;
     SOURCE_CHECK_BLOCK_AGREE;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?vars0 body0 vars body middle.
   source_openPisAtFvars np(cv_type cv0)0=SOME(vars0,body0) /\
   source_openPisAtFvars np(cv_type(FST h))0=SOME(vars,body) /\ LENGTH vars=LENGTH vars0 /\
   source_actualCachedDomsAt np fuel mode fe SourceInvalid 0 vars(MAP source_fvarTypeD vars0)st=INR(T,middle) /\
   uc_equiv(SND h)s0=SOME T /\ source_actualCachedBlockAgree t fuel mode fe np cv0 s0 middle=INR(unit,next)`
   (X_CHOOSE_THEN `vars0:kexpr list`(X_CHOOSE_THEN `body0:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `body:kexpr`
     (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_UNWRAP_RUN;
     SOURCE_LIFT_FUELED_TRUE;SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION;PAIR;FST;SND;
     SOURCE_OPEN_FIELD_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames 0(MAP source_fvarTypeD vars) /\
   source_rawFieldFrames 0(MAP source_fvarTypeD vars0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_checkDomsAt(source_pureKnot mode f)env SourceInvalid 0 vars(MAP source_fvarTypeD vars0)np)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\ source_fuelRuns
   (\f.source_checkBlockAgree(source_pureKnot mode f)env np cv0 s0 t)T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_checkDomsAt(source_pureKnot mode f)env SourceInvalid 0 vars
    (MAP source_fvarTypeD vars0)np=INR T /\
   source_checkBlockAgree(source_pureKnot mode f)env np cv0 s0 t=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_DOMS_AT_MONOTONE;SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_AGREE;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN
    ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE;FST;SND]])'''),
        ],
    ),
    'Source_choice_values': (
        'fa92de963eba53388add71a81f1522e092c58477cccd0072cc46f993de7b7715',
        [
            # SOURCE_NONEMPTY_INHABITED
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `motive=st_lamV S (st_app S nonempty A)(\h:V. st_truthVal S (?a:V. st_mem S a A))` THEN
  SUBGOAL_THEN `st_mem S motive(st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))` ASSUME_TAC THENL
   [EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_LAMV_MEM THEN
    ASM_SIMP_TAC[SOURCE_TRUTH_TYPEU; ST_ISTY_TYPEU]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:V. st_mem S x(st_app S nonempty A) ==>
    st_app S motive x=st_truthVal S (?a:V. st_mem S a A)` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN EXPAND_TAC "motive" THEN
    MP_TAC(BETA_RULE(SPECL [`S:st_ops`;`st_app S nonempty A:V`;
      `\h:V. st_truthVal S (?a:V. st_mem S a A)`;`x:V`] ST_APP_LAMV_ALL)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `minor=st_lamV S A(\a:V. st_pt S)` THEN
  SUBGOAL_THEN `st_mem S minor(source_nonemptyMinorType S intro A motive)` ASSUME_TAC THENL
   [EXPAND_TAC "minor" THEN REWRITE_TAC[SOURCE_NONEMPTY_MINOR_TYPE] THEN
    MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN (X_GEN_TAC `a:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `st_mem S (st_app S (st_app S intro A)a)(st_app S nonempty A)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NONEMPTY_INTRO_MEMBER THEN EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  let head=REWRITE_RULE[SOURCE_NONEMPTY_REC_TYPE] (ASSUME `st_mem S recursor(source_nonemptyRecType S nonempty intro u)`) in
  MP_TAC(List.fold_left (sp_apply (ASSUME `SetTheory S`)) head
   [ASSUME `st_mem S A(st_typeU S u)`;
    ASSUME `st_mem S motive(st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))`;
    ASSUME `st_mem S minor(source_nonemptyMinorType S intro A motive)`;
    ASSUME `st_mem S h(st_app S nonempty A)`]) THEN
  ASM_SIMP_TAC[ST_MEM_TRUTHVAL] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `motive=st_lamV S (st_app S nonempty A)(\h:V. st_truthVal S (?a:V. st_mem S a A))` THEN
  SUBGOAL_THEN `st_mem S motive(st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))` ASSUME_TAC THENL
   [EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[SOURCE_TRUTH_TYPEU; ST_ISTY_TYPEU]; ALL_TAC] THEN
  ABBREV_TAC `minor=st_lamV S A(\a:V. st_pt S)` THEN
  SUBGOAL_THEN `st_mem S minor(source_nonemptyMinorType S intro A motive)` ASSUME_TAC THENL
   [EXPAND_TAC "minor" THEN REWRITE_TAC[SOURCE_NONEMPTY_MINOR_TYPE] THEN MATCH_MP_TAC ST_LAMV_MEM THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!a:V. st_mem S a A ==> st_app S motive(st_app S (st_app S intro A)a)=st_truthVal S (?b:V. st_mem S b A)` ASSUME_TAC THENL
     [X_GEN_TAC `a:V` THEN DISCH_TAC THEN EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_APP_LAMV_ALL THEN
      ASM_MESON_TAC[SOURCE_NONEMPTY_INTRO_MEMBER]; ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  let head=REWRITE_RULE[SOURCE_NONEMPTY_REC_TYPE] (ASSUME `st_mem S recursor(source_nonemptyRecType S nonempty intro u)`) in
  MP_TAC(List.fold_left (sp_apply (ASSUME `SetTheory S`)) head
   [ASSUME `st_mem S A(st_typeU S u)`;
    ASSUME `st_mem S motive(st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))`;
    ASSUME `st_mem S minor(source_nonemptyMinorType S intro A motive)`;
    ASSUME `st_mem S h(st_app S nonempty A)`]) THEN
  EXPAND_TAC "motive" THEN ASM_SIMP_TAC[ST_APP_LAMV_ALL; ST_MEM_TRUTHVAL])'''),
            # SOURCE_CHOICE_MEMBER
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHOICE_VALUE; SOURCE_CHOICE_TYPE] THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `A:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:V. st_mem S a A` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_NONEMPTY_INHABITED THEN MAP_EVERY EXISTS_TAC
       [`nonempty:V`;`intro:V`;`recursor:V`;`u:num`;`h:V`] THEN ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_ACCEPT_TAC o SELECT_RULE)];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN
    EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[]])''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHOICE_VALUE; SOURCE_CHOICE_TYPE] THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `A:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:V. st_mem S a A` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_NONEMPTY_INHABITED]; DISCH_THEN(MATCH_ACCEPT_TAC o SELECT_RULE)];
    ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]])'''),
        ],
    ),
    'Source_axiom_members': (
        '653d6928bd7a7f9637510293540991be9c77d586b499c20f97edd6c7f955aefe',
        [
            # SOURCE_IFF_INTRO_TYPED
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_iffIntroName`;`source_iffIntroA`;
    `phi:kname->num`;`\i:num. (st_empty S:V)`;`[]:klevel list`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_IFF_INTRO_INSTANCE; SOURCE_IFF_INTRO_READING; SOURCE_AXIOM_HEAD_RHO] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_iffIntroName`;`source_iffIntroA`;
    `phi:kname->num`;`\i:num. (st_empty S:V)`;`[]:klevel list`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_IFF_INTRO_INSTANCE; SOURCE_IFF_INTRO_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[])'''),
            # SOURCE_IFF_REC_TYPED
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_iffRecName`;
    `CIRec(toConstantVal source_iffRecA)4 4 rules`;`phi:kname->num`;`\i:num. (st_empty S:V)`;`[LZero]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[toConstantVal; SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_IFF_REC_READING; SOURCE_AXIOM_HEAD_RHO] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_iffRecName`;
    `CIRec(toConstantVal source_iffRecA)4 4 rules`;`phi:kname->num`;`\i:num. (st_empty S:V)`;`[LZero]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[toConstantVal; SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_IFF_REC_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[])'''),
            # SOURCE_NONEMPTY_INTRO_TYPED
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_nonemptyIntroName`;`source_nonemptyIntroA`;
    `phi:kname->num`;`\i:num. (st_empty S:V)`;`[LParam uParamName]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_NONEMPTY_INTRO_READING; SOURCE_AXIOM_HEAD_RHO] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_nonemptyIntroName`;`source_nonemptyIntroA`;
    `phi:kname->num`;`\i:num. (st_empty S:V)`;`[LParam uParamName]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_NONEMPTY_INTRO_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[])'''),
            # SOURCE_NONEMPTY_REC_TYPED
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_nonemptyRecName`;
    `CIRec(toConstantVal source_nonemptyRecA)3 3 rules`;`phi:kname->num`;`\i:num. (st_empty S:V)`;`[LParam uParamName]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[toConstantVal; SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_NONEMPTY_REC_READING; SOURCE_AXIOM_HEAD_RHO] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_nonemptyRecName`;
    `CIRec(toConstantVal source_nonemptyRecA)3 3 rules`;`phi:kname->num`;`\i:num. (st_empty S:V)`;`[LParam uParamName]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[toConstantVal; SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_NONEMPTY_REC_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[])'''),
            # SOURCE_EQ_HEAD_LAW
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let lookup=CONJUNCT1(CONJUNCT2 inputs) in
    REWRITE_TAC[SOURCE_AXIOM_HEAD;MATCH_MP INTERP_ECONST_SOME lookup] THEN
    ACCEPT_TAC(MATCH_MP EM_EQ_LAW inputs)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_AXIOM_HEAD] THEN
  ASM_SIMP_TAC[INTERP_ECONST_SOME] THEN ASM_MESON_TAC[EM_EQ_LAW])'''),
            # SOURCE_PROPEXT_STORED_MEMBER
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f=List.nth(CONJUNCTS inputs) in
    let intro=SPEC `phi:kname->num` (MATCH_MP SOURCE_IFF_INTRO_TYPED (CONJ (f 1) (f 3))) in
    let recursor=SPEC `phi:kname->num` (MATCH_MP SOURCE_IFF_REC_TYPED (CONJ (f 1) (f 4))) in
    REWRITE_TAC[MATCH_MP SOURCE_PROPEXT_READING (end_itlist CONJ [f 0;f 1;f 2])] THEN
    ACCEPT_TAC(MATCH_MP SOURCE_PROPEXT_MEMBER (CONJ (f 0) (CONJ intro recursor)))))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_PROPEXT_READING] THEN
  MATCH_MP_TAC SOURCE_PROPEXT_MEMBER THEN MAP_EVERY EXISTS_TAC
   [`source_axiomHead S cval env phi source_iffIntroName []:V`;`source_axiomHead S cval env phi source_iffRecName [LZero]:V`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_IFF_INTRO_TYPED]; ASM_MESON_TAC[SOURCE_IFF_REC_TYPED]])'''),
            # SOURCE_CHOICE_STORED_MEMBER
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f=List.nth(CONJUNCTS inputs) in
    let intro=SPEC `phi:kname->num` (MATCH_MP SOURCE_NONEMPTY_INTRO_TYPED (CONJ (f 1) (f 2))) in
    let recursor=SPEC `phi:kname->num` (MATCH_MP SOURCE_NONEMPTY_REC_TYPED (CONJ (f 1) (f 3))) in
    REWRITE_TAC[SOURCE_CHOICE_READING] THEN
    ACCEPT_TAC(MATCH_MP SOURCE_CHOICE_MEMBER (CONJ (f 0) (CONJ intro recursor)))))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHOICE_READING] THEN
  MATCH_MP_TAC SOURCE_CHOICE_MEMBER THEN MAP_EVERY EXISTS_TAC
   [`source_axiomHead S cval env phi source_nonemptyIntroName [LParam uParamName]:V`;
    `source_axiomHead S cval env phi source_nonemptyRecName [LParam uParamName]:V`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_NONEMPTY_INTRO_TYPED]; ASM_MESON_TAC[SOURCE_NONEMPTY_REC_TYPED]])'''),
        ],
    ),
    'Source_identity_certificate': (
        '6bb9c709694d2cc096608349ce8c79eaa84783fa4875fda60d835b0dabe2affb',
        [
            # SOURCE_CLOSED_IDENTITY
            (br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env value phi rho=interp S cval env (ELam (EConst c [])(EBVar 0))phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_DEFEQ_EQUAL THEN MAP_EVERY EXISTS_TAC
      [`ps:kname list`;`[]:kname list`;`interp S cval env (EForall (EConst c [])(EConst c []))phi (rho:num->V)`] THEN
    ASM_SIMP_TAC[SOURCE_ID_LAMBDA_CLOSED; SOURCE_ID_LAMBDA_GRADED; SOURCE_ID_LAMBDA_MEMBER] THEN
    ASM_SIMP_TAC[el 6 (CONJUNCTS interp); ST_ISTY_PIV];
    ASM_SIMP_TAC[el 5 (CONJUNCTS interp); CONJUNCT1 interp; vpush; ST_APP_LAMV_ALL]])''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env value phi rho=interp S cval env (ELam (EConst c [])(EBVar 0))phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_DEFEQ_EQUAL THEN MAP_EVERY EXISTS_TAC
      [`ps:kname list`;`[]:kname list`;`interp S cval env (EForall (EConst c [])(EConst c []))phi (rho:num->V)`] THEN
    ASM_SIMP_TAC[SOURCE_ID_LAMBDA_CLOSED; SOURCE_ID_LAMBDA_GRADED; SOURCE_ID_LAMBDA_MEMBER; interp; ST_ISTY_PIV];
    ASM_SIMP_TAC[el 5 (CONJUNCTS interp); CONJUNCT1 interp; vpush; ST_APP_LAMV_ALL]])'''),
        ],
    ),
}
