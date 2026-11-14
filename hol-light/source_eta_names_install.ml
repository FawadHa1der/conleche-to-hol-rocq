(* Exact constructor stores preserve eta references; former stores require
   their generated constructor names to be available in the chosen support. *)
open Con_leche;;
open Source_eta_names;;
open Source_ctor_eta_shape;;
let SOURCE_SUM_CTORS_ETA_NAMES = prove
 (`!cs support env np. source_etaNames support env ==> source_etaNames support(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_ETA_NAMES_NONIND THEN
  ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_BLOCK_CTORS_ETA_NAMES = prove
 (`!css support env np. source_etaNames support env ==> source_etaNames support(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS] THEN ASM_MESON_TAC[SOURCE_SUM_CTORS_ETA_NAMES]);;
let SOURCE_FORMERS_ETA_NAMES = prove
 (`!cvs support env p isRec i. source_etaNames support env /\
   (!j cv. source_nthOption cvs j=SOME cv /\ caps_eta(source_blockCapsAt p(i+j)isRec) ==>
     ?ci. Env_find support(caps_etaCtor(source_blockCapsAt p(i+j)isRec))=SOME ci) ==>
   source_etaNames support(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ETA_NAMES_CONS THEN ASM_REWRITE_TAC[injectivity "constant_info"] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:constant_val`]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`cv:constant_val`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]]);;
let SOURCE_BLOCK_ETA_TARGET_PRESENT = prove
 (`!p env m isRec. source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   m<LENGTH(source_bs_members p) /\ caps_eta(source_blockCapsAt p m isRec) ==>
   ?ci. Env_find(source_consSumCtors(source_bs_nP p)(source_allCtors p)env)(caps_etaCtor(source_blockCapsAt p m isRec))=SOME ci`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`m:num`;`isRec:bool`]SOURCE_BLOCK_ETA_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM(cv,nf)(source_allCtors p)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS;SOURCE_FLAT_MEMBER] THEN EXISTS_TAC `source_ms_ctors(source_blockMemberAt p m)` THEN
    ASM_REWRITE_TAC[MEM] THEN REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `source_blockMemberAt p m` THEN
    ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  EXISTS_TAC `CICtor cv(source_bs_nP p)nf` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN ASM_REWRITE_TAC[]);;
let source_eta_names_install_theorems=[
 "SOURCE_SUM_CTORS_ETA_NAMES",SOURCE_SUM_CTORS_ETA_NAMES;
 "SOURCE_BLOCK_CTORS_ETA_NAMES",SOURCE_BLOCK_CTORS_ETA_NAMES;
 "SOURCE_FORMERS_ETA_NAMES",SOURCE_FORMERS_ETA_NAMES;
 "SOURCE_BLOCK_ETA_TARGET_PRESENT",SOURCE_BLOCK_ETA_TARGET_PRESENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES INSTALL VERIFIED] %s\n%!" name)source_eta_names_install_theorems;;
