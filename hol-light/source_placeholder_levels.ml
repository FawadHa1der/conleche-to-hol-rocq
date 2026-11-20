(* Exact placeholder-spine behavior under universe instantiation. An
   unreplaced member head is detected by the actual uniformity guard. *)
open Con_leche;;
open Source_universe_return_prefix;;
open Source_app_hole_shape;;
let SOURCE_LEVELS_PH_APP_EXACT = prove
 (`!n b e ks us.
   source_phApp b(source_instantiateLevels ks us e)n=
    source_optionMap(\q. (FST q,MAP(uc_subst ks us)(SND q)))(source_phApp b e n)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PH_APP;SOURCE_INSTANTIATELEVELS;SOURCE_OPTION_MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;SOURCE_INSTANTIATELEVELS;SOURCE_OPTION_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_OPTION_MAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_OPTION_MAP]);;
let SOURCE_PH_APP_ZERO = prove
 (`!b e c us. source_phApp b e 0=SOME(c,us) ==> e=EConst c us`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option";injectivity "option";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_PH_APP_SUCC = prove
 (`!n b e c us. source_phApp b e(SUC n)=SOME(c,us) ==>
   ?f ty. e=EApp f(EFVar(b+n)ty) /\ source_phApp b f n=SOME(c,us)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_PH_APP_SHORT = prove
 (`!k b e c us n. source_phApp b e k=SOME(c,us) /\ k<n ==>
   source_phApp b e n=NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kname#klevel list` ASSUME_TAC)
    (ISPEC `source_phApp b e n`(cases "option")) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`n:num`;`b:num`;`e:kexpr`;`FST(q:kname#klevel list)`;`SND(q:kname#klevel list)`]
    SOURCE_PH_APP_ARITY) THEN ASM_REWRITE_TAC[PAIR] THEN
  ASM_MESON_TAC[SOURCE_PH_APP_ARITY;LT_REFL]);;
let SOURCE_PH_UNREPLACED_HOLE = prove
 (`!k b e c us n f.
   source_phApp b e k=SOME(c,us) /\ (k<n \/ source_appHole f b n e=NONE) ==>
   source_appHole f b n e=NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_APP_HOLE] THEN
  SUBGOAL_THEN `source_phApp b e n=NONE` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_PH_APP_SHORT];REWRITE_TAC[SOURCE_OPTION_BIND]]);;
let SOURCE_UNREPLACED_MEMBER_HEAD = prove
 (`!k b e c us names lo hi limit f.
   source_phApp b e k=SOME(c,us) /\ MEM c names /\ k<=limit /\
   (k<limit \/ source_appHole f b limit e=NONE) ==>
   source_nestOcc names lo hi(source_replaceApps f b limit e)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `e=EConst c us` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[SOURCE_PH_APP_ZERO];ALL_TAC] THEN
    SUBGOAL_THEN `source_appHole f b limit(EConst c us)=NONE` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_PH_UNREPLACED_HOLE];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "head_ih") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?a ty. e=EApp a(EFVar(b+k)ty) /\ source_phApp b a k=SOME(c,us)`
    (X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_PH_APP_SUCC];ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `e=EApp a(EFVar(b+k)ty)`) THEN
  SUBGOAL_THEN `source_appHole f b limit(EApp a(EFVar(b+k)ty))=NONE` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SUC k`;`b:num`;`EApp a(EFVar(b+k)ty)`;`c:kname`;`us:klevel list`;
      `limit:num`;`f:kname->klevel list->kexpr option`] SOURCE_PH_UNREPLACED_HOLE) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC] THEN DISJ1_TAC THEN
  USE_THEN "head_ih" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`c:kname`;`us:klevel list`] THEN
  ASM_MESON_TAC[LE_SUC_LT;LT_IMP_LE]);;
let source_placeholder_levels_theorems=[
 "SOURCE_LEVELS_PH_APP_EXACT",SOURCE_LEVELS_PH_APP_EXACT;
 "SOURCE_PH_APP_ZERO",SOURCE_PH_APP_ZERO;
 "SOURCE_PH_APP_SUCC",SOURCE_PH_APP_SUCC;
 "SOURCE_PH_APP_SHORT",SOURCE_PH_APP_SHORT;
 "SOURCE_PH_UNREPLACED_HOLE",SOURCE_PH_UNREPLACED_HOLE;
 "SOURCE_UNREPLACED_MEMBER_HEAD",SOURCE_UNREPLACED_MEMBER_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PLACEHOLDER LEVELS VERIFIED] %s\n%!" name)source_placeholder_levels_theorems;;
