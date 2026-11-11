(* Actual source Nat basis installation supplies the initial constructed state. *)
open Con_leche;;
open Source_basis_stage;;
open Source_table_records;;
open Source_full_dispatch;;
open Source_builtin_state;;
let SOURCE_NAT_BASIS_EMPTY_RUN = prove
 (`source_checkBasis Env_empty BasisNat=INR(n_installedEnv Env_empty)`,
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_PREREQUISITE;SOURCE_BASIS_INSTALLED_EXACT;
   SOURCE_BASIS_DECLARATIONS;SOURCE_BASIS_FRESH;SOURCE_BASIS_NAMES;n_add;ENV_FIND;ENV_EMPTY;
   env_consts;env_tables;find_const;n_natRaw;n_zeroRaw;n_succRaw;ci_name;toConstantVal;cv_name;N_NAMES;EQ_SYM_EQ]);;
let SOURCE_NAT_FULL_SEED = new_definition
 `source_natFullSeed=SourceFullEnv(env_consts(n_installedEnv Env_empty))[]`;;
let SOURCE_NAT_SEED_FLATTEN = prove
 (`source_flattenEnv source_natFullSeed=n_installedEnv Env_empty`,
  REWRITE_TAC[SOURCE_NAT_FULL_SEED;SOURCE_FLATTEN_ENV;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;
   SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;n_installedEnv;n_succEnv;n_zeroEnv;n_natEnv;n_add;
   ENV_EMPTY;env_consts;env_tables]);;
let SOURCE_FULL_NAT_SEED_RUN = prove
 (`!r pins. source_checkFullDecl r pins source_fullEmpty(DeclBasis BasisNat)=INR source_natFullSeed`,
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT;SOURCE_FULL_EMPTY;SOURCE_FLATTEN_ENV;
   SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;GSYM ENV_EMPTY;
   SOURCE_NAT_BASIS_EMPTY_RUN;SOURCE_BIND_INR;SOURCE_FULL_SET_CONSTS;SOURCE_NAT_FULL_SEED;SOURCE_FULL_TABLES]);;
let SOURCE_NAT_SEED_STATE = prove
 (`!S cval. SetTheory S ==>
   source_builtinState S(source_basisReading BasisNat S cval)(source_flattenEnv source_natFullSeed)`,
  REWRITE_TAC[SOURCE_NAT_SEED_FLATTEN] THEN MESON_TAC[SOURCE_BUILTIN_STATE_NAT;SOURCE_NAT_BASIS_EMPTY_RUN]);;
let SOURCE_NAT_SEED_KNOT = prove
 (`!S cval phi fuel mode. SetTheory S /\ source_verifiedChecks mode ==>
   source_callsSound S(source_basisReading BasisNat S cval)(source_flattenEnv source_natFullSeed)phi(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_NAT_SEED_STATE;SOURCE_BUILTIN_STATE_KNOT]);;
let source_nat_seed_theorems = [
 "SOURCE_NAT_BASIS_EMPTY_RUN",SOURCE_NAT_BASIS_EMPTY_RUN;
 "SOURCE_NAT_SEED_FLATTEN",SOURCE_NAT_SEED_FLATTEN;
 "SOURCE_FULL_NAT_SEED_RUN",SOURCE_FULL_NAT_SEED_RUN;
 "SOURCE_NAT_SEED_STATE",SOURCE_NAT_SEED_STATE;
 "SOURCE_NAT_SEED_KNOT",SOURCE_NAT_SEED_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAT SEED VERIFIED] %s\n%!" name)source_nat_seed_theorems;;
