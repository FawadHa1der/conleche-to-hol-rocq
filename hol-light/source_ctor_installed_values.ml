(* Exact post-installation lookup and semantic assignments for constructors. *)
open Con_leche;;
open Source_ctor_installed_model;;
let SOURCE_CTORS_LOOKUP_OTHER = prove
 (`!cs np env n. ~MEM n(MAP(\c. cv_name(FST c))cs) ==>
   Env_find(source_consSumCtors np cs env)n=Env_find env n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;MEM;DE_MORGAN_THM;SOURCE_CONS_SUM_CTORS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_MESON_TAC[]);;
let SOURCE_CTORS_LOOKUP_MEMBER = prove
 (`!cs np env cv nf. source_nameNodup(MAP(\c. cv_name(FST c))cs) /\ MEM(cv,nf)cs ==>
   Env_find(source_consSumCtors np cs env)(cv_name cv)=SOME(CICtor cv np nf)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;SOURCE_NAME_NODUP;MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2(SUBST_ALL_TAC o SYM)ASSUME_TAC)) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN
    REWRITE_TAC[SOURCE_CONS_SUM_CTORS;FST;SND] THEN ASM_SIMP_TAC[SOURCE_CTORS_LOOKUP_OTHER] THEN
    REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal];
    REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FORMER_READINGS_MEMBER = prove
 (`!cvs w cval cv phi. source_nameNodup(MAP cv_name cvs) /\ MEM cv cvs ==>
   source_formerReadings cvs 0(\i cv. w cv)cval(cv_name cv)phi=w cv phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j. source_nthOption cvs j=SOME(cv:constant_val)`(X_CHOOSE_TAC `j:num`) THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EXISTS_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`0`;`\i:num. \cv:constant_val. (w:constant_val->(kname->num)->V)cv`;
    `cval:kname->(kname->num)->V`;`j:num`;`cv:constant_val`;`phi:kname->num`]SOURCE_FORMER_READINGS_INDEX) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_CTOR_READINGS_MEMBER = prove
 (`!S cval env next out ctx iws p outs cv nf phi.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) ==>
   source_recordedCtorReadings S cval env next out ctx iws p outs(cv_name cv)phi=
    source_recordedCtorValue S cval env next out ctx iws p outs cv phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECORDED_CTOR_READINGS] THEN
  MATCH_MP_TAC SOURCE_FORMER_READINGS_MEMBER THEN
  ASM_REWRITE_TAC[GSYM MAP_o;o_DEF] THEN REWRITE_TAC[MEM_MAP] THEN
  EXISTS_TAC `(cv:constant_val,nf:num)` THEN ASM_REWRITE_TAC[FST]);;
let SOURCE_RECORDED_CTOR_READINGS_OLD = prove
 (`!S cval env next out ctx iws p outs n ci phi.
   source_formersFresh out(MAP FST(source_allCtors p)) /\ Env_find out n=SOME ci ==>
   source_recordedCtorReadings S cval env next out ctx iws p outs n phi=next n phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECORDED_CTOR_READINGS] THEN
  MATCH_MP_TAC SOURCE_FORMER_READINGS_OTHER THEN
  UNDISCH_TAC `source_formersFresh out(MAP FST(source_allCtors p))` THEN
  REWRITE_TAC[SOURCE_FORMERS_FRESH;GSYM ALL_MEM;MEM_MAP] THEN ASM_MESON_TAC[distinctness "option"]);;
let source_ctor_installed_values_theorems=[
 "SOURCE_CTORS_LOOKUP_OTHER",SOURCE_CTORS_LOOKUP_OTHER;
 "SOURCE_CTORS_LOOKUP_MEMBER",SOURCE_CTORS_LOOKUP_MEMBER;
 "SOURCE_FORMER_READINGS_MEMBER",SOURCE_FORMER_READINGS_MEMBER;
 "SOURCE_RECORDED_CTOR_READINGS_MEMBER",SOURCE_RECORDED_CTOR_READINGS_MEMBER;
 "SOURCE_RECORDED_CTOR_READINGS_OLD",SOURCE_RECORDED_CTOR_READINGS_OLD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR INSTALLED VALUES VERIFIED] %s\n%!" name)source_ctor_installed_values_theorems;;
