(* Runtime structure metadata is recovered from exact source stores. *)
open Con_leche;;
open Source_ctor_eta_shape;;
let SOURCE_CTORS_INDUCTIVE_OLD = prove
 (`!cs np env n cv caps. Env_find(source_consSumCtors np cs env)n=SOME(CIIndAll cv caps) ==>
   Env_find env n=SOME(CIIndAll cv caps)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`np:num`;`MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option";distinctness "constant_info"]);;
let SOURCE_FORMERS_LOOKUP_ORIGIN = prove
 (`!cvs p isRec i env n cv caps. source_nameNodup(MAP cv_name cvs) /\
   Env_find(source_consBlockInds p isRec cvs i env)n=SOME(CIIndAll cv caps) ==>
   Env_find env n=SOME(CIIndAll cv caps) \/
   ?j. source_nthOption cvs j=SOME cv /\ n=cv_name cv /\ caps=source_blockCapsAt p(i+j)isRec`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `MEM(n:kname)(MAP cv_name cvs)` THENL
   [DISJ2_TAC;ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]] THEN
  UNDISCH_TAC `MEM(n:kname)(MAP cv_name cvs)` THEN REWRITE_TAC[MEM_MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?j. source_nthOption cvs j=SOME(former:constant_val)`(X_CHOOSE_TAC `j:num`) THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EXISTS_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`p:source_block_shape`;`isRec:bool`;`i:num`;`env:kenv`;`j:num`;`former:constant_val`]
    SOURCE_FORMERS_LOOKUP_INDEX) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_MESON_TAC[injectivity "option";injectivity "constant_info"]);;
let SOURCE_BLOCK_ETA_CTOR_COUNTS = prove
 (`!p m isRec env cv np nf. source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   m<LENGTH(source_bs_members p) /\ caps_eta(source_blockCapsAt p m isRec) /\
   Env_find(source_consSumCtors(source_bs_nP p)(source_allCtors p)env)(caps_etaCtor(source_blockCapsAt p m isRec))=SOME(CICtor cv np nf) ==>
   np=caps_etaParams(source_blockCapsAt p m isRec) /\ nf=caps_etaFields(source_blockCapsAt p m isRec)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`m:num`;`isRec:bool`]SOURCE_BLOCK_ETA_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM(ctor,fields)(source_allCtors p)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS;SOURCE_FLAT_MEMBER] THEN EXISTS_TAC `source_ms_ctors(source_blockMemberAt p m)` THEN
    ASM_REWRITE_TAC[MEM] THEN REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `source_blockMemberAt p m` THEN
    ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_allCtors p`;`source_bs_nP p`;`env:kenv`;`ctor:constant_val`;`fields:num`]SOURCE_CTORS_LOOKUP_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[injectivity "option";injectivity "constant_info"]);;
let source_ctor_eta_origins_theorems=[
 "SOURCE_CTORS_INDUCTIVE_OLD",SOURCE_CTORS_INDUCTIVE_OLD;
 "SOURCE_FORMERS_LOOKUP_ORIGIN",SOURCE_FORMERS_LOOKUP_ORIGIN;
 "SOURCE_BLOCK_ETA_CTOR_COUNTS",SOURCE_BLOCK_ETA_CTOR_COUNTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ETA ORIGINS VERIFIED] %s\n%!" name)source_ctor_eta_origins_theorems;;
