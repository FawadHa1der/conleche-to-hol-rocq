(* Concrete source metadata excludes the native zero-parameter formers from
   positive-container coverage; Eq retains its actual two parameters. *)
open Con_leche;;
open Source_target_major;;
open Source_nest_records;;
open Source_nest_context;;
open Source_nest_syntax;;
open Source_block_shape;;
open Source_syntax;;
let SOURCE_NATIVE_FALSE_CONTAINER = prove
 (`!env. Env_find env falseName=SOME falseCI ==>
   source_targetCtorsOf env falseName=SOME(0,[])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;
   falseCI;caps_ctors;caps_nparams;SOURCE_FILTER_MAP;LET_DEF;LET_END_DEF]);;
let SOURCE_NATIVE_EMPTY_CONTAINER = prove
 (`!env. Env_find env emptyName=SOME emptyCI ==>
   source_targetCtorsOf env emptyName=SOME(0,[])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;
   emptyCI;caps_ctors;caps_nparams;SOURCE_FILTER_MAP;LET_DEF;LET_END_DEF]);;
let SOURCE_NATIVE_QUOT_CONTAINER = prove
 (`!env. Env_find env quotName=SOME q_raw ==>
   source_targetCtorsOf env quotName=SOME(0,[])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;
   q_raw;caps_ctors;caps_nparams;SOURCE_FILTER_MAP;LET_DEF;LET_END_DEF]);;
let SOURCE_NATIVE_NAT_CONTAINER = prove
 (`!env. Env_find env natName=SOME n_natRaw /\ Env_find env natZeroName=SOME n_zeroRaw /\
   Env_find env natSuccName=SOME n_succRaw ==>
   source_targetCtorsOf env natName=SOME(0,[(toConstantVal n_zeroRaw,0);(toConstantVal n_succRaw,1)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;
   n_natRaw;n_zeroRaw;n_succRaw;n_natT;caps_ctors;caps_nparams;SOURCE_FILTER_MAP;
   SOURCE_OPTION_BIND;SOURCE_NEST_CTOR_ENTRY;cv_type;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;
   getAppFn;LET_DEF;LET_END_DEF;ADD_CLAUSES;ONE;FST;SND;MAP;toConstantVal]);;
let SOURCE_NATIVE_EQ_CONTAINER = prove
 (`!env. Env_find env eqName=SOME eqCI /\ Env_find env eqReflName=SOME e_reflRaw ==>
   source_targetCtorsOf env eqName=SOME(2,[(toConstantVal e_reflRaw,0)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;
   eqCI;e_reflRaw;e_reflType;e_ap3;e_ap2;e_eqConst;caps_ctors;caps_nparams;SOURCE_FILTER_MAP;
   SOURCE_OPTION_BIND;SOURCE_NEST_CTOR_ENTRY;cv_type;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;
   getAppFn;LET_DEF;LET_END_DEF;ADD_CLAUSES;num_CONV `2`;ONE;FST;SND;MAP;toConstantVal]);;
let source_native_container_counts_theorems=[
 "SOURCE_NATIVE_FALSE_CONTAINER",SOURCE_NATIVE_FALSE_CONTAINER;
 "SOURCE_NATIVE_EMPTY_CONTAINER",SOURCE_NATIVE_EMPTY_CONTAINER;
 "SOURCE_NATIVE_QUOT_CONTAINER",SOURCE_NATIVE_QUOT_CONTAINER;
 "SOURCE_NATIVE_NAT_CONTAINER",SOURCE_NATIVE_NAT_CONTAINER;
 "SOURCE_NATIVE_EQ_CONTAINER",SOURCE_NATIVE_EQ_CONTAINER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE CONTAINER COUNTS VERIFIED] %s\n%!" name)source_native_container_counts_theorems;;
