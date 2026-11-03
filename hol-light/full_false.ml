(* Byte-record False recognition for the complete scanner.  Object ordering,
   escaped spellings and whitespace are handled by scan_record itself. *)
let FULL_PARSELINES_APPEND_INV = prove
 (`!before after st final. full_parseLines (APPEND before after) st = INR final
   ==> ?mid. full_parseLines before st = INR mid /\ full_parseLines after mid = INR final`,
  REWRITE_TAC[FULL_PARSELINES_APPEND; FULL_BIND_EQ]);;
let FULL_PARSELINES_CONS_INV = prove
 (`!line rest st final record. scan_record line = ScanOK record [] /\
    full_parseLines (CONS line rest) st = INR final
    ==> ?mid. full_applyLine st record = INR mid /\ full_parseLines rest mid = INR final`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `full_parseLines (CONS line rest) st = INR final` THEN
  ASM_REWRITE_TAC[full_parseLines; FULL_BIND_EQ]);;
let () = Printf.printf "[FULL FALSE] FULL_NAME_FALSE\n%!";;
let FULL_NAME_FALSE = prove
 (`!st st' i value. table_get (st_names st) 0 = SOME NAnon /\
    full_num sk_pre value = 0 /\ full_str sk_str value = [70;97;108;115;101] /\
    full_applyLine st (FullIndexed sk_in i sk_str value) = INR st'
    ==> table_get (st_names st') i = SOME falseName`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `full_applyLine st (FullIndexed sk_in i sk_str value) = INR st'` THEN
  ASM_REWRITE_TAC[full_applyLine; full_nameOf; full_name; full_lookup; full_bind; full_fresh] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"; injectivity "sum"] THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[st_names; TABLE_GET_INSERT_SAME; falseName]);;
let () = Printf.printf "[FULL FALSE] FULL_CONST_FALSE\n%!";;
let FULL_CONST_FALSE = prove
 (`!st st' i j value. table_get (st_names st) i = SOME falseName /\
    full_num sk_name value = i /\ full_nums sk_us value = [] /\
    full_applyLine st (FullIndexed sk_ie j sk_const value) = INR st'
    ==> table_get (st_exprs st') j = SOME (EConst falseName [])`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `full_applyLine st (FullIndexed sk_ie j sk_const value) = INR st'` THEN
  ASM_REWRITE_TAC[full_applyLine; full_exprOf; full_name; full_lookup; full_bind; full_fresh;
    sk_in; sk_il; sk_ie; sk_const; sk_bvar; sk_sort; ARITH_EQ; full_mapM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"; injectivity "sum"] THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[st_exprs; TABLE_GET_INSERT_SAME]);;
let () = Printf.printf "[FULL FALSE] FULL_THM_FALSE\n%!";;
let FULL_THM_FALSE = prove
 (`!st st' j value. table_get (st_exprs st) j = SOME (EConst falseName []) /\
    full_num sk_type value = j /\ full_nums sk_levelParams value = [] /\
    full_applyLine st (FullDeclaration sk_thm value) = INR st'
    ==> ?n vl. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) vl) (st_decls st')`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `full_applyLine st (FullDeclaration sk_thm value) = INR st'` THEN
  ASM_REWRITE_TAC[full_applyLine; full_declOf; full_cvOf; full_name; full_expr; full_lookup;
    sk_thm; sk_inductive; sk_axiom; sk_def; ARITH_EQ; full_mapM] THEN
  OPTION_CASES_TAC `table_get (st_names st) (full_num sk_name value)` THEN
  ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN
  OPTION_CASES_TAC `table_get (st_exprs st) (full_num sk_value value)` THEN
  ASM_REWRITE_TAC[full_bind; distinctness "sum"; injectivity "sum"] THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[st_decls; MEM_APPEND; MEM] THEN MESON_TAC[]);;
let full_hasFalseRecords = new_definition
 `full_hasFalseRecords lines <=>
  ?before middle tail after nl el tl i j nv ev tv.
    lines = APPEND before (CONS nl (APPEND middle (CONS el (APPEND tail (CONS tl after))))) /\
    scan_record nl = ScanOK (FullIndexed sk_in i sk_str nv) [] /\
    full_num sk_pre nv = 0 /\ full_str sk_str nv = [70;97;108;115;101] /\
    scan_record el = ScanOK (FullIndexed sk_ie j sk_const ev) [] /\
    full_num sk_name ev = i /\ full_nums sk_us ev = [] /\
    scan_record tl = ScanOK (FullDeclaration sk_thm tv) [] /\
    full_num sk_type tv = j /\ full_nums sk_levelParams tv = []`;;
let () = Printf.printf "[FULL FALSE] FULL_PARSELINES_FALSE_RECORDS\n%!";;
let FULL_PARSELINES_FALSE_RECORDS = prove
 (`!lines final. full_hasFalseRecords lines /\ full_parseLines lines StateD_init = INR final
   ==> ?n v. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) v) (st_decls final)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[full_hasFalseRecords] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FULL_PARSELINES_APPEND_INV) THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:state_d` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`nl:num list`; `APPEND (middle:(num list) list) (CONS el (APPEND tail (CONS tl after)))`;
    `s0:state_d`; `final:state_d`; `FullIndexed sk_in i sk_str nv`] FULL_PARSELINES_CONS_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FULL_PARSELINES_APPEND_INV) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:state_d` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`el:num list`; `APPEND (tail:(num list) list) (CONS tl after)`;
    `s2:state_d`; `final:state_d`; `FullIndexed sk_ie j sk_const ev`] FULL_PARSELINES_CONS_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s3:state_d` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FULL_PARSELINES_APPEND_INV) THEN
  DISCH_THEN(X_CHOOSE_THEN `s4:state_d` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`tl:num list`; `after:(num list) list`;
    `s4:state_d`; `final:state_d`; `FullDeclaration sk_thm tv`] FULL_PARSELINES_CONS_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s5:state_d` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `table_get (st_names s0) 0 = SOME NAnon` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`before:(num list) list`; `StateD_init`; `s0:state_d`] FULL_PARSELINES_KEEPS) THEN
    ASM_REWRITE_TAC[KEEPS_DEF; STATED_INIT; st_names; table_get; FST; SND] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `table_get (st_names s1) i = SOME falseName` ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_NAME_FALSE THEN MAP_EVERY EXISTS_TAC [`s0:state_d`; `nv:scan_value`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `table_get (st_names s2) i = SOME falseName` ASSUME_TAC THENL
   [ASM_MESON_TAC[FULL_PARSELINES_KEEPS; KEEPS_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN `table_get (st_exprs s3) j = SOME (EConst falseName [])` ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_CONST_FALSE THEN MAP_EVERY EXISTS_TAC [`s2:state_d`; `i:num`; `ev:scan_value`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `table_get (st_exprs s4) j = SOME (EConst falseName [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[FULL_PARSELINES_KEEPS; KEEPS_DEF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s4:state_d`; `s5:state_d`; `j:num`; `tv:scan_value`] FULL_THM_FALSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname` (X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:kname`; `v:kexpr`] THEN
  ASM_MESON_TAC[FULL_PARSELINES_KEEPS; KEEPS_DEF]);;
let full_chunksHaveFalseRecords = new_definition
 `full_chunksHaveFalseRecords chunks <=> full_hasFalseRecords (splitLines (concatBytes chunks))`;;
let FULL_PARSECHUNKS_FALSE_RECORDS = prove
 (`!chunks st. full_chunksHaveFalseRecords chunks /\ full_parseChunks chunks = INR st
   ==> ?n v. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) v) (st_decls st)`,
  REWRITE_TAC[full_chunksHaveFalseRecords; full_parseChunks; FULL_PARSELINES_FALSE_RECORDS]);;
let () = Printf.printf "[FULL FALSE] FULL_NO_FALSE_RECORDS\n%!";;
let FULL_NO_FALSE_RECORDS = prove
 (`!C chunks. SetTheoryCore (C:V set_core) /\ full_chunksHaveFalseRecords chunks
   ==> ?err. full_runPipeline chunks = INL err`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `full_parseChunks chunks` (cases "sum")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `err:full_failure` ASSUME_TAC)
    (X_CHOOSE_THEN `st:state_d` ASSUME_TAC)) THENL
   [EXISTS_TAC `FullFrontendFailure err` THEN ASM_REWRITE_TAC[full_runPipeline; builtinPreludeE];
    MP_TAC(ISPECL [`chunks:(num list) list`; `st:state_d`] FULL_PARSECHUNKS_FALSE_RECORDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:kname` (X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)) THEN
    MATCH_MP_TAC FULL_NO_FALSE_PARSED THEN
    MAP_EVERY EXISTS_TAC [`C:V set_core`; `st:state_d`; `n:kname`; `[]:kname list`; `v:kexpr`] THEN
    ASM_REWRITE_TAC[]]);;
let () = assert (List.length(axioms()) = 3); assert (hyp FULL_NO_FALSE_RECORDS = []);
 Printf.printf "[FULL FRONTEND] BYTE_RECORD_NO_FALSE: %s\n%!" (string_of_thm FULL_NO_FALSE_RECORDS);;
