(* The source block's name-uniqueness guard identifies every temporary
   former by its real list position and exact installed metadata. *)
open Con_leche;;
open Source_former_fold;;
let SOURCE_FORMERS_LOOKUP_INDEX = prove
 (`!cvs p isRec i env j cv. source_nameNodup(MAP cv_name cvs) /\ source_nthOption cvs j=SOME cv ==>
   Env_find(source_consBlockInds p isRec cvs i env)(cv_name cv)=SOME(CIIndAll cv(source_blockCapsAt p(i+j)isRec))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[MAP;SOURCE_NAME_NODUP;SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(cv:constant_val)=h` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMERS_LOOKUP_OTHER;ADD_CLAUSES] THEN
    REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal];
    REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`p:source_block_shape`;`isRec:bool`;`SUC i`;
     `MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)`;`n:num`;`cv:constant_val`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_ACCEPTED_FORMERS_FRESH = prove
 (`!r env p isRec out cvs p1.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nameNodup(source_memberNames p) ==>
   source_formersFresh env cvs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FORMERS_FRESH] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];
    REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_RUN]]);;
let SOURCE_ACCEPTED_CONTEXT_POSITION = prove
 (`!r env p isRec out cvs p1 ctx hs j cv.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs j=SOME cv ==>
   j<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)j NAnon)=SOME(CIIndAll cv(source_blockCapsAt p1 j isRec))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p /\ source_ctxNames ctx=source_memberNames p1 /\
    source_ctxFind ctx=Env_find out /\ source_ctxSort ctx=source_bs_resSort p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_ctxNames ctx /\ source_nameNodup(MAP cv_name cvs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `j<LENGTH(source_ctxNames ctx) /\ source_getDefault(source_ctxNames ctx)j NAnon=cv_name cv` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(cvs:constant_val list)j=SOME cv` THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
    UNDISCH_TAC `MAP cv_name cvs=source_ctxNames ctx` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[LENGTH_MAP;SOURCE_GET_DEFAULT;EL_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `source_checkBlockInds r env p isRec=INR(out,(cvs,p1))` THEN
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`env:kenv`;`j:num`;`cv:constant_val`]
   SOURCE_FORMERS_LOOKUP_INDEX) THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let source_former_positions_theorems = [
 "SOURCE_FORMERS_LOOKUP_INDEX",SOURCE_FORMERS_LOOKUP_INDEX;
 "SOURCE_ACCEPTED_FORMERS_FRESH",SOURCE_ACCEPTED_FORMERS_FRESH;
 "SOURCE_ACCEPTED_CONTEXT_POSITION",SOURCE_ACCEPTED_CONTEXT_POSITION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER POSITIONS VERIFIED] %s\n%!" name)source_former_positions_theorems;;
