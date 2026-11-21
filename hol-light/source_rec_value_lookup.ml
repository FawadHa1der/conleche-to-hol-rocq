(* Exact finite readings and lookup for the real final recursor store.
   The value family is computed in the preceding constructor model. *)
open Con_leche;;
open Source_former_values;;
open Source_resolution_lookup_growth;;
open Source_resolution_reading;;
let SOURCE_REC_READINGS = new_definition
 `source_recReadings (rows:(constant_val#source_target_major#kexpr list)list) i w cval=
   source_formerReadings(MAP FST rows)i w cval`;;
let SOURCE_REC_READINGS_INDEX = prove
 (`!rows i w cval j q phi. source_nameNodup(MAP(\q. cv_name(FST q))rows) /\
   source_nthOption rows j=SOME q ==>
   source_recReadings rows i w cval(cv_name(FST q))phi=w(i+j)(FST q)phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_REC_READINGS] THEN
  MATCH_MP_TAC SOURCE_FORMER_READINGS_INDEX THEN
  ASM_REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP]);;
let SOURCE_RECS_LOOKUP_OTHER = prove
 (`!rows find p i env n. ~MEM n(MAP(\q. cv_name(FST q))rows) ==>
   Env_find(source_consBlockRecsT find p i rows env)n=Env_find env n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;MAP;MEM;DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_MESON_TAC[]);;
let SOURCE_RECS_LOOKUP_INDEX = prove
 (`!rows find p i env j q. source_nameNodup(MAP(\q. cv_name(FST q))rows) /\
   source_nthOption rows j=SOME q ==>
   Env_find(source_consBlockRecsT find p i rows env)(cv_name(FST q))=
   SOME(CIRec(FST q)(source_majorIdxAt p(i+j))(source_rulePrefixAt p(i+j))
    (source_tgtStoredRules find(FST q)(source_rulePrefixAt p(i+j))(FST(SND q))(SND(SND q))))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[MAP;SOURCE_NAME_NODUP;SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(q:constant_val#source_target_major#kexpr list)=h` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_CONS_BLOCK_RECS_T;SOURCE_RECS_LOOKUP_OTHER;ADD_CLAUSES] THEN
    REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal];
    REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`find:kname->constant_info option`;`p:source_block_shape`;`SUC i`;
     `MK_env(CONS(CIRec(FST h)(source_majorIdxAt p i)(source_rulePrefixAt p i)
       (source_tgtStoredRules find(FST h)(source_rulePrefixAt p i)(FST(SND h))(SND(SND h))))
       (env_consts env))(env_tables env)`;
     `n:num`;`q:constant_val#source_target_major#kexpr list`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_RECS_RETAINED_READINGS = prove
 (`!rows find p i env cval w.
   ALL(\q. Env_find env(cv_name(FST q))=NONE)rows ==>
   source_retainedNames cval env(source_recReadings rows i w cval)(source_consBlockRecsT find p i rows env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~MEM(n:kname)(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `q:constant_val#source_target_major#kexpr list` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `source_resolved env n` THEN REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_RECS_LOOKUP_OTHER;SOURCE_REC_READINGS;SOURCE_FORMER_READINGS_OTHER;GSYM MAP_o;o_DEF]);;
let source_rec_value_lookup_theorems=[
 "SOURCE_REC_READINGS_INDEX",SOURCE_REC_READINGS_INDEX;
 "SOURCE_RECS_LOOKUP_OTHER",SOURCE_RECS_LOOKUP_OTHER;
 "SOURCE_RECS_LOOKUP_INDEX",SOURCE_RECS_LOOKUP_INDEX;
 "SOURCE_RECS_RETAINED_READINGS",SOURCE_RECS_RETAINED_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC VALUE LOOKUP VERIFIED] %s\n%!" name)source_rec_value_lookup_theorems;;
