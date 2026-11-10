(* Static subsingleton laws for installed unitlike formers. General block
   models must establish these laws for the metadata they install. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_inference;;
open Source_nat_reduction;;
let SOURCE_UNIT_TYPES = new_definition
 `source_unitTypes S cval env <=> !n cv caps. Env_find env n=SOME(CIIndAll cv caps) /\ caps_unitlike caps /\
   ~(MEM n source_reservedBasisNames) ==>
   !phi:kname->num. !args x y. LENGTH args=caps_unitParams caps /\ st_IsTy S(spine_apps S(cval n phi)args) /\
   st_mem S x(spine_apps S(cval n phi)args) /\ st_mem S y(spine_apps S(cval n phi)args) ==> x=y`;;
let SOURCE_UNIT_TYPES_EMPTY = prove
 (`!S cval. source_unitTypes S cval Env_empty`,
  REWRITE_TAC[SOURCE_UNIT_TYPES;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_UNIT_TYPE_MEMBERS = prove
 (`!S cval env phi d ty tn us cv caps rho x y. source_unitTypes S cval env /\
   getAppFn ty=EConst tn us /\ Env_find env tn=SOME(CIIndAll cv caps) /\ caps_unitlike caps /\
   ~(MEM tn source_reservedBasisNames) /\ LENGTH(getAppArgs ty)=caps_unitParams caps /\
   st_IsTy S(interp S cval env(source_readAt d ty)phi rho) /\
   st_mem S x(interp S cval env(source_readAt d ty)phi rho) /\
   st_mem S y(interp S cval env(source_readAt d ty)phi rho) ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d ty=mkAppN(EConst tn us)(MAP(source_readAt d)(getAppArgs ty))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d ty)phi rho=
   spine_apps S(cval tn(Level_substFn phi(cv_lparams cv)us))
    (MAP(\e. interp S cval env e phi rho)(MAP(source_readAt d)(getAppArgs ty)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[SPINE_INTERP_APPS] THEN
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `tn:kname`;`us:klevel list`;`CIIndAll cv caps`]INTERP_ECONST_SOME) THEN
    ASM_REWRITE_TAC[toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;ALL_TAC] THEN
  UNDISCH_TAC `source_unitTypes S cval env` THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`Level_substFn phi(cv_lparams cv)us`;
   `MAP(\e. interp S cval env e phi rho)(MAP(source_readAt d)(getAppArgs ty))`;`x:V`;`y:V`]) THEN
  ASM_REWRITE_TAC[LENGTH_MAP]);;
let source_unit_types_theorems = [
 "SOURCE_UNIT_TYPES_EMPTY",SOURCE_UNIT_TYPES_EMPTY;
 "SOURCE_UNIT_TYPE_MEMBERS",SOURCE_UNIT_TYPE_MEMBERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNIT TYPES VERIFIED] %s\n%!" name)source_unit_types_theorems;;
