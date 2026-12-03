(* K metadata is an executable declaration invariant: every visible
   K-enabled former names exactly one constructor. *)
open Con_leche;;

open Source_value_install;;
open Source_block_metadata;;
open Source_rec_store;;
open Source_ctor_k_shape;;
let SOURCE_CONSTANT_K_SHAPE = new_definition
 `source_constantKShape ci <=> !cv caps. ci=CIIndAll cv caps ==> caps_ruleK caps ==> LENGTH(caps_ctors caps)=1`;;
let SOURCE_K_SHAPE_STATE = new_definition
 `source_kShapeState env <=> !n ci. Env_find env n=SOME ci ==> source_constantKShape ci`;;
let SOURCE_CONSTANT_K_FORMER = prove
 (`!cv caps. source_constantKShape(CIIndAll cv caps) <=> (caps_ruleK caps ==> LENGTH(caps_ctors caps)=1)`,
  REWRITE_TAC[SOURCE_CONSTANT_K_SHAPE;injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_CONSTANT_K_OTHER = prove
 (`(!cv. source_constantKShape(CIAxiom cv)) /\
   (!cv value hint. source_constantKShape(CIDefn cv value hint)) /\
   (!cv. source_constantKShape(CIThm cv)) /\
   (!cv np nf. source_constantKShape(CICtor cv np nf)) /\
   (!cv mi rp rules. source_constantKShape(CIRec cv mi rp rules))`,
  REWRITE_TAC[SOURCE_CONSTANT_K_SHAPE;distinctness "constant_info"]);;
let SOURCE_K_SHAPE_EMPTY = prove
 (`source_kShapeState Env_empty`,
  REWRITE_TAC[SOURCE_K_SHAPE_STATE;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_K_SHAPE_LOOKUP = prove
 (`!env n cv caps. source_kShapeState env /\ Env_find env n=SOME(CIIndAll cv caps) /\ caps_ruleK caps ==>
   LENGTH(caps_ctors caps)=1`,
  MESON_TAC[SOURCE_K_SHAPE_STATE;SOURCE_CONSTANT_K_FORMER]);;
let SOURCE_K_SHAPE_CONS = prove
 (`!env ci. source_kShapeState env /\ source_constantKShape ci ==>
   source_kShapeState(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_K_SHAPE_STATE] THEN MESON_TAC[SOURCE_LOOKUP_FRESH_ENTRY]);;
let SOURCE_K_SHAPE_SAME_CONSTS = prove
 (`!env out. env_consts out=env_consts env ==> (source_kShapeState out <=> source_kShapeState env)`,
  REWRITE_TAC[SOURCE_K_SHAPE_STATE;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_K_SHAPE_BLOCK_FORMER = prove
 (`!cv p i isRec. source_constantKShape(CIIndAll cv(source_blockCapsAt p i isRec))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTANT_K_FORMER] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`i:num`;`isRec:bool`]SOURCE_BLOCK_K_LAYOUT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `c:constant_val` STRIP_ASSUME_TAC)] THEN
  ASM_REWRITE_TAC[LENGTH;GSYM ONE]);;
let SOURCE_K_SHAPE_INSTALL_INDS = prove
 (`!cvs p isRec i env. source_kShapeState env ==>
   source_kShapeState(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN
  ASM_REWRITE_TAC[SOURCE_K_SHAPE_BLOCK_FORMER]);;
let SOURCE_K_SHAPE_INSTALL_SUM_CTORS = prove
 (`!cs np env. source_kShapeState env ==> source_kShapeState(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN
  ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER]);;
let SOURCE_K_SHAPE_INSTALL_CTORS = prove
 (`!css np env. source_kShapeState env ==> source_kShapeState(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS] THEN ASM_MESON_TAC[SOURCE_K_SHAPE_INSTALL_SUM_CTORS]);;
let SOURCE_K_SHAPE_INSTALL_RECS = prove
 (`!rows find p i env. source_kShapeState env ==> source_kShapeState(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN
  ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER]);;
let source_k_capability_state_theorems=[
 "SOURCE_CONSTANT_K_FORMER",SOURCE_CONSTANT_K_FORMER;
 "SOURCE_CONSTANT_K_OTHER",SOURCE_CONSTANT_K_OTHER;
 "SOURCE_K_SHAPE_EMPTY",SOURCE_K_SHAPE_EMPTY;
 "SOURCE_K_SHAPE_LOOKUP",SOURCE_K_SHAPE_LOOKUP;
 "SOURCE_K_SHAPE_CONS",SOURCE_K_SHAPE_CONS;
 "SOURCE_K_SHAPE_SAME_CONSTS",SOURCE_K_SHAPE_SAME_CONSTS;
 "SOURCE_K_SHAPE_BLOCK_FORMER",SOURCE_K_SHAPE_BLOCK_FORMER;
 "SOURCE_K_SHAPE_INSTALL_INDS",SOURCE_K_SHAPE_INSTALL_INDS;
 "SOURCE_K_SHAPE_INSTALL_SUM_CTORS",SOURCE_K_SHAPE_INSTALL_SUM_CTORS;
 "SOURCE_K_SHAPE_INSTALL_CTORS",SOURCE_K_SHAPE_INSTALL_CTORS;
 "SOURCE_K_SHAPE_INSTALL_RECS",SOURCE_K_SHAPE_INSTALL_RECS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K CAPABILITY STATE VERIFIED] %s\n%!" name)source_k_capability_state_theorems;;
