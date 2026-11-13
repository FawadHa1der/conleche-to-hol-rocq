(* Source constructor loops validate each stored raw signature in the
   temporary former environment. Flattening retains exactly those checks. *)
open Con_leche;;
open Source_resolution_ctor_checks;;
let SOURCE_FLAT_ALL = prove
 (`!xss:(A list)list. !P. ALL P(source_flat xss) <=> ALL(ALL P)xss`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FLAT;ALL;ALL_APPEND]);;
let SOURCE_CHECKED_CTOR_SIGNATURES = prove
 (`!members r support env p css sorts.
   source_checkBlockCtors r support env p members=INR(css,sorts) ==>
   ALL(\cv. source_checkConstantVal r env cv=INR T)(MAP FST(source_flat css))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_FLAT_ALL] THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`r:source_calls`;`support:kenv`;`env:kenv`;`p:source_block_shape`;
    `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN ASM_REWRITE_TAC[FST]);;
let SOURCE_CHECKED_CTOR_READY = prove
 (`!S cval env r w cv.
   SetTheory S /\ (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\
   (!phi rho. st_mem S(w phi)(interp S cval env(cv_type cv)phi rho)) ==>
   Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames /\
   !phi rho. GradedDenoted S cval env(cv_type cv)phi rho /\ st_IsTy S(interp S cval env(cv_type cv)phi rho) /\
     st_mem S(w phi)(interp S cval env(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`cv:constant_val`;`rho:num->V`]
    SOURCE_DECLARATION_TYPE) THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]);;
let SOURCE_CTORS_READY_CHECKED = prove
 (`!S cval env r cvs w i.
   SetTheory S /\ (!phi. source_callsSound S cval env phi r) /\
   ALL(\cv. source_checkConstantVal r env cv=INR T)cvs /\
   (!cv phi rho. MEM cv cvs ==> st_mem S(w cv phi)(interp S cval env(cv_type cv)phi rho)) ==>
   source_formersReady S env cval(\j cv. w cv)i cvs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FORMERS_READY_BY_INDEX THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`cv:constant_val`] THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `MEM(cv:constant_val)cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;
    `(w:constant_val->(kname->num)->V)cv`;`cv:constant_val`]SOURCE_CHECKED_CTOR_READY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];MESON_TAC[]]);;
let source_ctor_checked_signatures_theorems=[
 "SOURCE_FLAT_ALL",SOURCE_FLAT_ALL;
 "SOURCE_CHECKED_CTOR_SIGNATURES",SOURCE_CHECKED_CTOR_SIGNATURES;
 "SOURCE_CHECKED_CTOR_READY",SOURCE_CHECKED_CTOR_READY;
 "SOURCE_CTORS_READY_CHECKED",SOURCE_CTORS_READY_CHECKED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR CHECKED SIGNATURES VERIFIED] %s\n%!" name)source_ctor_checked_signatures_theorems;;
