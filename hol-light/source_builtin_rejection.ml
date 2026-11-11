(* False declarations are rejected at their actual source fold position.
   No use is made of the legacy declaration checker. *)
open Con_leche;;
open Source_builtin_initial;;
let SOURCE_FULL_THEOREM_INSTALLED = prove
 (`!r pins fe cv value out. source_checkFullDecl r pins fe(DeclThm cv value)=INR out ==>
   MEM(CIThm cv)(env_consts(source_flattenEnv out))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS;
   SOURCE_CHECK_THEOREM_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_CONSTS;env_consts;MEM]);;
let SOURCE_BUILTIN_THEOREM_REJECT = prove
 (`!S cval fe out mode fuel pins cv value. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_verifiedChecks mode /\ cv_type cv=EConst falseName[] ==>
   ~(source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclThm cv value)=INR out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `EnvModel S(source_flattenEnv out)` ASSUME_TAC THENL
   [REWRITE_TAC[ENVMODEL_DEF] THEN ASM_MESON_TAC[SOURCE_FULL_BUILTIN_THEOREM;SOURCE_BUILTIN_STATE;GEM_LEGACY];
    MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv out`;`CIThm cv`]NO_CONSTANT_OF_FALSE) THEN
    ASM_REWRITE_TAC[toConstantVal] THEN ASM_MESON_TAC[SOURCE_FULL_THEOREM_INSTALLED;MODEL_OF_ENVMODEL]]);;
let SOURCE_BUILTIN_FOLD_FALSE = prove
 (`!ds S cval fe out mode fuel pins cv value. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_verifiedChecks mode /\ ALL source_builtinDecl ds /\ MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_checkFullFold(source_pureKnot mode fuel)pins fe ds=INR out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM];
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;MEM] THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `source_checkFullFold(source_pureKnot mode fuel)pins fe(CONS h t)=INR out` THEN
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN
    DISCH_THEN(X_CHOOSE_THEN `next:source_full_env` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_BUILTIN_THEOREM_REJECT];
      SUBGOAL_THEN `?nextval. source_builtinState S nextval(source_flattenEnv next)` STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC SOURCE_BUILTIN_DECL_STATE THEN
        MAP_EVERY EXISTS_TAC[`h:kdeclaration`;`cval:kname->(kname->num)->V`;`fe:source_full_env`;
         `mode:source_mode`;`fuel:num`;`pins:nat_pin_set list`] THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[]]]]);;
let SOURCE_BUILTIN_INITIAL_FALSE_DECL = prove
 (`!ds S mode fuel pins cv value out. SetTheory S /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BUILTIN_FOLD_FALSE THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`\c:kname. \psi:kname->num. st_empty S`;`cv:constant_val`;`value:kexpr`] THEN
  ASM_SIMP_TAC[SOURCE_FLATTEN_FULL_EMPTY;SOURCE_BUILTIN_STATE_EMPTY]);;
let SOURCE_BUILTIN_INITIAL_FALSE_DECL_FROM_CORE = prove
 (`!C ds mode fuel pins cv value out. SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   MEM(DeclThm cv value)ds /\ cv_type cv=EConst falseName[] ==>
   ~(source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_BUILTIN_INITIAL_FALSE_DECL]);;
let source_builtin_rejection_theorems = [
 "SOURCE_FULL_THEOREM_INSTALLED",SOURCE_FULL_THEOREM_INSTALLED;
 "SOURCE_BUILTIN_THEOREM_REJECT",SOURCE_BUILTIN_THEOREM_REJECT;
 "SOURCE_BUILTIN_FOLD_FALSE",SOURCE_BUILTIN_FOLD_FALSE;
 "SOURCE_BUILTIN_INITIAL_FALSE_DECL",SOURCE_BUILTIN_INITIAL_FALSE_DECL;
 "SOURCE_BUILTIN_INITIAL_FALSE_DECL_FROM_CORE",SOURCE_BUILTIN_INITIAL_FALSE_DECL_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN REJECTION VERIFIED] %s\n%!" name)source_builtin_rejection_theorems;;
