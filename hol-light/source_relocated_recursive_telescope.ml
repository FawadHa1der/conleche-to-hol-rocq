(* Recover the generated recursive telescope from its checked opening,
   including the actual selected domain and all erased index-leaf data. *)
open Con_leche;;
open Source_relocated_domains;;
open Source_erased_strip;;
open Source_case_values;;
let SOURCE_OPENED_DOMAIN_ENTRY = prove
 (`!n ty a xs tail i. source_openPisAtFvars n ty a=SOME(xs,tail) /\ i<n ==>
   source_nthOption(MAP source_fvarTypeD xs)i=SOME(source_fvarTypeD(source_getDefault xs i(EBVar 0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(xs:kexpr list)=n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION;LENGTH_MAP;EL_MAP;SOURCE_GET_DEFAULT]);;
let SOURCE_RELOCATED_RECURSIVE_TELESCOPE = prove
 (`!n ty a xs tail generatedTy b ys result i k tele leaf.
   source_openPisAtFvars n ty a=SOME(xs,tail) /\
   source_openPisAtFvars n generatedTy b=SOME(ys,result) /\ source_fvarRange ty<=a /\ i<n /\
   source_stripPis k(source_fvarTypeD(source_getDefault xs i(EBVar 0)))=SOME(tele,leaf) ==>
   ?ws teleR leafR.
    source_targetPiDomsWith ys ty=SOME ws /\
    source_stripPis k(source_getDefault ws i(EBVar 0))=SOME(teleR,leafR) /\
    MAP(source_renameFree(source_moveIndex a b))tele=MAP source_eraseFVarTys teleR /\
    source_renameFree(source_moveIndex a b)leaf=source_eraseFVarTys leafR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_targetPiDomsWith xs ty=SOME(MAP source_fvarTypeD xs) /\
    source_nthOption(MAP source_fvarTypeD xs)i=SOME(source_fvarTypeD(source_getDefault xs i(EBVar 0)))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_DOMAINS;SOURCE_OPENED_DOMAIN_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ty:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`generatedTy:kexpr`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`ty:kexpr`;`MAP source_fvarTypeD xs`;`i:num`;
    `source_fvarTypeD(source_getDefault xs i(EBVar 0))`]SOURCE_RELOCATED_FIELD_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_getDefault ws i(EBVar 0)=field` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_DEFAULT_EXACT];ALL_TAC] THEN
  MP_TAC(SPECL[`k:num`;`source_fvarTypeD(source_getDefault xs i(EBVar 0))`;`tele:kexpr list`;
    `leaf:kexpr`;`source_moveIndex a b`]SOURCE_RENAME_FREE_STRIP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`k:num`;`source_renameFree(source_moveIndex a b)(source_fvarTypeD(source_getDefault xs i(EBVar 0)))`;
    `field:kexpr`;`MAP(source_renameFree(source_moveIndex a b))tele`;`source_renameFree(source_moveIndex a b)leaf`]
    SOURCE_STRIP_ERASED_EQ) THEN
  REWRITE_TAC[SOURCE_RENAME_FREE_ERASE;GSYM MAP_o;o_DEF;ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `teleR:kexpr list`(X_CHOOSE_THEN `leafR:kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`ws:kexpr list`;`teleR:kexpr list`;`leafR:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_relocated_recursive_telescope_theorems=[
 "SOURCE_OPENED_DOMAIN_ENTRY",SOURCE_OPENED_DOMAIN_ENTRY;
 "SOURCE_RELOCATED_RECURSIVE_TELESCOPE",SOURCE_RELOCATED_RECURSIVE_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RELOCATED RECURSIVE TELESCOPE VERIFIED] %s\n%!" name)source_relocated_recursive_telescope_theorems;;
