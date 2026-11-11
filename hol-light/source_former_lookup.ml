(* Lookup after the actual former installation follows the last installed
   occurrence, including duplicate names. Every visible block name still
   denotes one of the declarations that was checked for this block. *)
open Con_leche;;
open Source_former_results;;
let SOURCE_FORMERS_LOOKUP_OTHER = prove
 (`!cvs p isRec i env n. ~MEM n(MAP cv_name cvs) ==>
   Env_find(source_consBlockInds p isRec cvs i env)n=Env_find env n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;MAP;MEM;DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_MESON_TAC[]);;
let SOURCE_FORMERS_LOOKUP_PRESENT = prove
 (`!cvs p isRec i env n. MEM n(MAP cv_name cvs) ==>
   ?cv caps. MEM cv cvs /\ Env_find(source_consBlockInds p isRec cvs i env)n=SOME(CIIndAll cv caps)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;MEM;SOURCE_CONS_BLOCK_INDS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM(n:kname)(MAP cv_name t)` THENL
   [SUBGOAL_THEN `?cv caps. MEM cv t /\
      Env_find(source_consBlockInds p isRec t(SUC i)(MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)))n=SOME(CIIndAll cv caps)`
     (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[];MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC[`h:constant_val`;`source_blockCapsAt p i isRec`] THEN
    ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER] THEN
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_MESON_TAC[]]);;
let SOURCE_FORMERS_LOOKUP_MEMBER = prove
 (`!cvs p isRec i env n cv caps. MEM n(MAP cv_name cvs) /\
   Env_find(source_consBlockInds p isRec cvs i env)n=SOME(CIIndAll cv caps) ==> MEM cv cvs`,
  MESON_TAC[SOURCE_FORMERS_LOOKUP_PRESENT;injectivity "option";injectivity "constant_info"]);;
let SOURCE_ACCEPTED_FORMER_LOOKUP = prove
 (`!r env p isRec out cvs p1 m cv caps.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ m<LENGTH(source_memberNames p1) /\
   Env_find out(source_getDefault(source_memberNames p1)m NAnon)=SOME(CIIndAll cv caps) ==> MEM cv cvs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_memberNames p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_memberNames p1)m NAnon)(MAP cv_name cvs)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  UNDISCH_TAC `source_checkBlockInds r env p isRec=INR(out,(cvs,p1))` THEN
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_MEMBER]);;
let source_former_lookup_theorems = [
 "SOURCE_FORMERS_LOOKUP_OTHER",SOURCE_FORMERS_LOOKUP_OTHER;
 "SOURCE_FORMERS_LOOKUP_PRESENT",SOURCE_FORMERS_LOOKUP_PRESENT;
 "SOURCE_FORMERS_LOOKUP_MEMBER",SOURCE_FORMERS_LOOKUP_MEMBER;
 "SOURCE_ACCEPTED_FORMER_LOOKUP",SOURCE_ACCEPTED_FORMER_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER LOOKUP VERIFIED] %s\n%!" name)source_former_lookup_theorems;;
