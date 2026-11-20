(* The selected recursive telescope is transported through renaming and
   annotation erasure, preserving every domain and its final leaf. *)
open Con_leche;;
open Source_renamed_telescope;;
open Source_former_parameters;;
let SOURCE_RENAME_FREE_STRIP = prove
 (`!n e ds body f. source_stripPis n e=SOME(ds,body) ==>
   source_stripPis n(source_renameFree f e)=SOME(MAP(source_renameFree f)ds,source_renameFree f body)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(ds:kexpr list)=n /\ source_mkPis ds body=e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP(source_renameFree f)ds`;`source_renameFree f body`]SOURCE_STRIP_MK_PIS) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;GSYM SOURCE_RENAME_FREE_MK_PIS]);;
let SOURCE_ERASE_STRIP = prove
 (`!n e. source_optionMap(\q. (MAP source_eraseFVarTys(FST q),source_eraseFVarTys(SND q)))(source_stripPis n e)=
   source_stripPis n(source_eraseFVarTys e)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND;MAP];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a1:kexpr`) THEN
  STRUCT_CASES_TAC(ISPEC `source_stripPis n a1`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;MAP;FST;SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;MAP;FST;SND]);;
let SOURCE_STRIP_ERASED_EQ = prove
 (`!n e f ds body.
   source_eraseFVarTys e=source_eraseFVarTys f /\ source_stripPis n e=SOME(ds,body) ==>
   ?es result. source_stripPis n f=SOME(es,result) /\
    MAP source_eraseFVarTys ds=MAP source_eraseFVarTys es /\ source_eraseFVarTys body=source_eraseFVarTys result`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_optionMap(\q. (MAP source_eraseFVarTys(FST q),source_eraseFVarTys(SND q)))(source_stripPis n f)=
   SOME(MAP source_eraseFVarTys ds,source_eraseFVarTys body)` MP_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_STRIP] THEN MP_TAC(SPECL[`n:num`;`e:kexpr`]SOURCE_ERASE_STRIP) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP;FST;SND] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_OPTION_MAP_SOME;EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN MESON_TAC[]]);;
let source_erased_strip_theorems=[
 "SOURCE_RENAME_FREE_STRIP",SOURCE_RENAME_FREE_STRIP;
 "SOURCE_ERASE_STRIP",SOURCE_ERASE_STRIP;
 "SOURCE_STRIP_ERASED_EQ",SOURCE_STRIP_ERASED_EQ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ERASED STRIP VERIFIED] %s\n%!" name)source_erased_strip_theorems;;
