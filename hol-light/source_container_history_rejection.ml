(* A theorem record is checked at its actual accepted prefix. No later
   retention or primitive-only declaration restriction is needed. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_full_dispatch;;
open Source_builtin_rejection;;
open Source_container_history_initial;;
let SOURCE_FULL_FOLD_MEMBER_STEP = prove
 (`!ds r pins fe out decl.
   source_checkFullFold r pins fe ds=INR out /\ MEM decl ds ==>
   ?prefix before after.
     source_checkFullFold r pins fe prefix=INR before /\
     source_checkFullDecl r pins before decl=INR after`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_checkFullFold r pins fe(CONS h t)=INR out`) THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `h:kdeclaration=decl` THENL
   [MAP_EVERY EXISTS_TAC[`[]:kdeclaration list`;`fe:source_full_env`;`mid:source_full_env`] THEN
    ASM_REWRITE_TAC[SOURCE_CHECK_FULL_FOLD];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(decl:kdeclaration)t` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`pins:nat_pin_set list`;
    `mid:source_full_env`;`out:source_full_env`;`decl:kdeclaration`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:kdeclaration list`
    (X_CHOOSE_THEN `before:source_full_env`(X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`CONS(h:kdeclaration)prefix`;`before:source_full_env`;`after:source_full_env`] THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR]);;
let SOURCE_CONTAINER_INITIAL_FALSE_DECL = prove
 (`!S mode pins ds cv value out.
   SetTheory S /\ source_verifiedChecks mode /\
   MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;
    `source_fullEmpty`;`out:source_full_env`;`DeclThm cv value`]SOURCE_FULL_FOLD_MEMBER_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:kdeclaration list`
    (X_CHOOSE_THEN `before:source_full_env`(X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_checkFullFold(source_core mode)pins source_fullEmpty
    (APPEND prefix[DeclThm cv value])=INR after` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FULL_FOLD_APPEND;SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND prefix[DeclThm cv value]`;`S:st_ops`;`mode:source_mode`;
    `pins:nat_pin_set list`;`after:source_full_env`;`CIThm cv`]SOURCE_CONTAINER_INITIAL_NO_FALSE) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN
  ASM_MESON_TAC[SOURCE_FULL_THEOREM_INSTALLED]);;
let SOURCE_CONTAINER_INITIAL_FALSE_DECL_FROM_CORE = prove
 (`!C mode pins ds cv value out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_CONTAINER_INITIAL_FALSE_DECL]);;
let source_container_history_rejection_theorems=[
 "SOURCE_FULL_FOLD_MEMBER_STEP",SOURCE_FULL_FOLD_MEMBER_STEP;
 "SOURCE_CONTAINER_INITIAL_FALSE_DECL",SOURCE_CONTAINER_INITIAL_FALSE_DECL;
 "SOURCE_CONTAINER_INITIAL_FALSE_DECL_FROM_CORE",SOURCE_CONTAINER_INITIAL_FALSE_DECL_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER DECLARATION REJECTION VERIFIED] %s\n%!" name)source_container_history_rejection_theorems;;
