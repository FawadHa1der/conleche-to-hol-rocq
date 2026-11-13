(* Installing the actual context annotations does not change the erased
   crest syntax: every lookup returns the variable at its original index. *)
open Con_leche;;
open Source_canonical_erasure;;
open Source_crest_opened;;
open Source_bound_variables;;
let SOURCE_ERASE_INDEXED_REPLACEMENT = prove
 (`!e f. (!i h. f i=SOME h ==> ?ty. h=EFVar i ty) ==>
   source_eraseFVarTys(source_replaceFVars f e)=source_eraseFVarTys e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN X_GEN_TAC `f:num->kexpr option` THEN
    DISCH_TAC THEN REWRITE_TAC[SOURCE_REPLACE_FVARS] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`h:kexpr`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ty':kexpr` SUBST1_TAC) THEN REWRITE_TAC[SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[]]);;
let SOURCE_ERASE_KEY_MAP = prove
 (`!ds holes e. source_boundVariables(APPEND ds holes) ==>
   source_eraseFVarTys(source_replaceFVars(source_nestKeyMap ds holes)e)=source_eraseFVarTys e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ERASE_INDEXED_REPLACEMENT THEN
  ASM_MESON_TAC[SOURCE_KEY_MAP_APPEND;SOURCE_BOUND_VARIABLES]);;
let SOURCE_CREST_ERASED_INTERMEDIATE = prove
 (`!names us ds holes cty crest. source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes cty=SOME crest ==>
   ?opened. source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME opened /\
     source_eraseFVarTys crest=source_eraseFVarTys
       (source_replaceApps(source_nestCanonSub names us(LENGTH ds))0(LENGTH ds)opened)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `opened:kexpr` THEN ASM_SIMP_TAC[SOURCE_ERASE_KEY_MAP]);;
let source_crest_key_erasure_theorems=[
 "SOURCE_ERASE_INDEXED_REPLACEMENT",SOURCE_ERASE_INDEXED_REPLACEMENT;
 "SOURCE_ERASE_KEY_MAP",SOURCE_ERASE_KEY_MAP;
 "SOURCE_CREST_ERASED_INTERMEDIATE",SOURCE_CREST_ERASED_INTERMEDIATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST KEY ERASURE VERIFIED] %s\n%!" name)source_crest_key_erasure_theorems;;
