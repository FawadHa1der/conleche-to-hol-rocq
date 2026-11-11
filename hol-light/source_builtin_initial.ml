(* The concrete source fold constructs its model from the empty state. The
   syntactic scope restriction is precisely the primitive-recursors predicate. *)
open Con_leche;;
open Source_builtin_fold;;
let SOURCE_BUILTIN_STATE_EMPTY = prove
 (`!S cval. SetTheory S ==> source_builtinState S cval Env_empty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN
  ASM_SIMP_TAC[SOURCE_GRADED_EMPTY;SOURCE_SCOPE_EMPTY;SOURCE_NAT_CERTIFIED_EMPTY;SOURCE_WF_CERTIFIED_EMPTY;
   SOURCE_REDUCE_INVARIANT_EMPTY;SOURCE_STRUCTURE_LAWS_EMPTY;SOURCE_BUILTIN_RECURSORS_EMPTY;SOURCE_NAT_GUARDED_EMPTY]);;
let SOURCE_FLATTEN_FULL_EMPTY = prove
 (`source_flattenEnv source_fullEmpty=Env_empty`,
  REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;
   SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;ENV_EMPTY]);;
let SOURCE_BUILTIN_INITIAL_STATE = prove
 (`!ds S mode fuel pins out. SetTheory S /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out ==>
   ?cval. source_builtinState S cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BUILTIN_FOLD_STATE THEN
  MAP_EVERY EXISTS_TAC [`ds:kdeclaration list`;`\c:kname. \psi:kname->num. st_empty S`;`source_fullEmpty`;
   `mode:source_mode`;`fuel:num`;`pins:nat_pin_set list`] THEN
  ASM_SIMP_TAC[SOURCE_FLATTEN_FULL_EMPTY;SOURCE_BUILTIN_STATE_EMPTY]);;
let SOURCE_BUILTIN_INITIAL_MODEL = prove
 (`!ds S mode fuel pins out. SetTheory S /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out ==>
   EnvModel S(source_flattenEnv out)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN MESON_TAC[SOURCE_BUILTIN_INITIAL_STATE;SOURCE_BUILTIN_STATE;GEM_LEGACY]);;
let SOURCE_BUILTIN_INITIAL_KNOT = prove
 (`!ds S mode fuel pins out. SetTheory S /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out ==>
   ?cval. !phi n checks. source_verifiedChecks checks ==> source_callsSound S cval(source_flattenEnv out)phi(source_pureKnot checks n)`,
  MESON_TAC[SOURCE_BUILTIN_INITIAL_STATE;SOURCE_BUILTIN_STATE_KNOT]);;
let SOURCE_BUILTIN_INITIAL_NO_FALSE = prove
 (`!ds S mode fuel pins out ci. SetTheory S /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out /\
   MEM ci(env_consts(source_flattenEnv out)) /\ cv_type(toConstantVal ci)=EConst falseName[] ==> F`,
  MESON_TAC[SOURCE_BUILTIN_INITIAL_MODEL;MODEL_OF_ENVMODEL;NO_CONSTANT_OF_FALSE]);;
let SOURCE_BUILTIN_INITIAL_MODEL_FROM_CORE = prove
 (`!C ds mode fuel pins out. SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_BUILTIN_INITIAL_MODEL]);;
let SOURCE_BUILTIN_INITIAL_NO_FALSE_FROM_CORE = prove
 (`!C ds mode fuel pins out ci. SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins source_fullEmpty ds=INR out /\
   MEM ci(env_consts(source_flattenEnv out)) /\ cv_type(toConstantVal ci)=EConst falseName[] ==> F`,
  MESON_TAC[ST_FROM_CORE;SOURCE_BUILTIN_INITIAL_NO_FALSE]);;
let source_builtin_initial_theorems = [
 "SOURCE_BUILTIN_STATE_EMPTY",SOURCE_BUILTIN_STATE_EMPTY;
 "SOURCE_FLATTEN_FULL_EMPTY",SOURCE_FLATTEN_FULL_EMPTY;
 "SOURCE_BUILTIN_INITIAL_STATE",SOURCE_BUILTIN_INITIAL_STATE;
 "SOURCE_BUILTIN_INITIAL_MODEL",SOURCE_BUILTIN_INITIAL_MODEL;
 "SOURCE_BUILTIN_INITIAL_KNOT",SOURCE_BUILTIN_INITIAL_KNOT;
 "SOURCE_BUILTIN_INITIAL_NO_FALSE",SOURCE_BUILTIN_INITIAL_NO_FALSE;
 "SOURCE_BUILTIN_INITIAL_MODEL_FROM_CORE",SOURCE_BUILTIN_INITIAL_MODEL_FROM_CORE;
 "SOURCE_BUILTIN_INITIAL_NO_FALSE_FROM_CORE",SOURCE_BUILTIN_INITIAL_NO_FALSE_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN INITIAL VERIFIED] %s\n%!" name)source_builtin_initial_theorems;;
