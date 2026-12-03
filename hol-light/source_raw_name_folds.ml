(* Name uniqueness is structural. These folds consume the freshness
   established by literal declaration guards; they require no model. *)
open Con_leche;;
open Source_indexed_push_chain;;
open Source_declaration_checks;;
open Source_basis_stage;;
open Source_former_fold;;
open Source_block_formers;;
open Source_block_metadata;;
open Source_ctor_model_fold;;
open Source_rec_value_model;;
open Source_rec_store;;
let SOURCE_RAW_NAMES_UNIQUE = new_definition
 `source_rawNamesUnique env <=> source_nameNodup(MAP ci_name(env_consts env))`;;
let SOURCE_RAW_NAMES_CONSTS = prove
 (`!env out. env_consts out=env_consts env ==>
   (source_rawNamesUnique out <=> source_rawNamesUnique env)`,
  SIMP_TAC[SOURCE_RAW_NAMES_UNIQUE]);;
let SOURCE_RAW_NAMES_CONS = prove
 (`!env ci. source_rawNamesUnique env /\ Env_find env(ci_name ci)=NONE ==>
   source_rawNamesUnique(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_RAW_NAMES_UNIQUE;env_consts;MAP;SOURCE_NAME_NODUP;
    ENV_FIND;SOURCE_INDEXED_FIND_NONE_NAMES] THEN MESON_TAC[]);;
let SOURCE_RAW_NAMES_CHECKED_CONS = prove
 (`!r env cv ci. source_rawNamesUnique env /\ ci_name ci=cv_name cv /\
   source_checkConstantVal r env cv=INR T ==>
   source_rawNamesUnique(MK_env(CONS ci(env_consts env))(env_tables env))`,
  MESON_TAC[SOURCE_RAW_NAMES_CONS;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_RAW_NAMES_BASIS_FOLD = prove
 (`!ds env. source_rawNamesUnique env /\ source_basisFresh ds env ==>
   source_rawNamesUnique(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_FRESH;SOURCE_BASIS_INSTALLED] THEN
  ASM_MESON_TAC[SOURCE_RAW_NAMES_CONS;n_add]);;
let SOURCE_RAW_NAMES_BASIS_RUN = prove
 (`!env kind out. source_rawNamesUnique env /\ source_checkBasis env kind=INR out ==>
   source_rawNamesUnique out`,
  MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_RAW_NAMES_BASIS_FOLD]);;
let SOURCE_RAW_NAMES_FORMERS = prove
 (`!cvs p isRec i env. source_rawNamesUnique env /\ source_formersFresh env cvs ==>
   source_rawNamesUnique(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[SOURCE_CONS_BLOCK_INDS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP;SOURCE_RAW_NAMES_CONS;ci_name;toConstantVal]);;
let SOURCE_RAW_NAMES_CTORS = prove
 (`!cs np env. source_rawNamesUnique env /\ source_formersFresh env(MAP FST cs) ==>
   source_rawNamesUnique(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[SOURCE_CONS_SUM_CTORS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP;SOURCE_RAW_NAMES_CONS;ci_name;toConstantVal]);;
let SOURCE_RAW_NAMES_BLOCK_CTORS = prove
 (`!css np env. source_rawNamesUnique env /\ source_formersFresh env(MAP FST(source_flat css)) ==>
   source_rawNamesUnique(source_consBlockCtors np css env)`,
  REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT] THEN MESON_TAC[SOURCE_RAW_NAMES_CTORS]);;
let SOURCE_RAW_NAMES_RECS = prove
 (`!rows find p i env. source_rawNamesUnique env /\ source_formersFresh env(MAP FST rows) ==>
   source_rawNamesUnique(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[SOURCE_CONS_BLOCK_RECS_T];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_FRESH_CONSTANT_TAIL;SOURCE_RAW_NAMES_CONS;MAP;ci_name;toConstantVal]);;
let source_raw_name_folds_theorems=[
 "SOURCE_RAW_NAMES_CONSTS",SOURCE_RAW_NAMES_CONSTS;
 "SOURCE_RAW_NAMES_CONS",SOURCE_RAW_NAMES_CONS;
 "SOURCE_RAW_NAMES_CHECKED_CONS",SOURCE_RAW_NAMES_CHECKED_CONS;
 "SOURCE_RAW_NAMES_BASIS_FOLD",SOURCE_RAW_NAMES_BASIS_FOLD;
 "SOURCE_RAW_NAMES_BASIS_RUN",SOURCE_RAW_NAMES_BASIS_RUN;
 "SOURCE_RAW_NAMES_FORMERS",SOURCE_RAW_NAMES_FORMERS;
 "SOURCE_RAW_NAMES_CTORS",SOURCE_RAW_NAMES_CTORS;
 "SOURCE_RAW_NAMES_BLOCK_CTORS",SOURCE_RAW_NAMES_BLOCK_CTORS;
 "SOURCE_RAW_NAMES_RECS",SOURCE_RAW_NAMES_RECS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RAW NAME FOLDS VERIFIED] %s\n%!" name)source_raw_name_folds_theorems;;
