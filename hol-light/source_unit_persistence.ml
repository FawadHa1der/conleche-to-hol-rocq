(* Unitlike former laws persist through ordinary constant installation. *)
open Con_leche;;
open Source_unit_types;;
let SOURCE_UNIT_TYPES_NONIND = prove
 (`!S cval env ci w. source_unitTypes S cval env /\ (!cv caps. ~(ci=CIIndAll cv caps)) ==>
   source_unitTypes S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_CASES_TAC `ci_name ci=n` THENL
   [ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;injectivity "option"] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;extend_cval] THEN
    UNDISCH_TAC `source_unitTypes S cval env` THEN REWRITE_TAC[SOURCE_UNIT_TYPES;ENV_FIND] THEN MESON_TAC[]]);;
let SOURCE_UNIT_TYPES_RESERVED = prove
 (`!S cval env ci w. source_unitTypes S cval env /\ MEM(ci_name ci)source_reservedBasisNames ==>
   source_unitTypes S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_CASES_TAC `ci_name ci=n` THENL
   [ASM_MESON_TAC[];
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;extend_cval] THEN
    UNDISCH_TAC `source_unitTypes S cval env` THEN REWRITE_TAC[SOURCE_UNIT_TYPES;ENV_FIND] THEN MESON_TAC[]]);;
let SOURCE_UNIT_TYPES_ORDINARY = prove
 (`!S cval env cv value hint w. source_unitTypes S cval env ==>
   source_unitTypes S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
   source_unitTypes S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)) /\
   source_unitTypes S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIThm cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`w:(kname->num)->V`]SOURCE_UNIT_TYPES_NONIND);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;`w:(kname->num)->V`]SOURCE_UNIT_TYPES_NONIND);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;`w:(kname->num)->V`]SOURCE_UNIT_TYPES_NONIND)] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let source_unit_persistence_theorems = [
 "SOURCE_UNIT_TYPES_NONIND",SOURCE_UNIT_TYPES_NONIND;
 "SOURCE_UNIT_TYPES_RESERVED",SOURCE_UNIT_TYPES_RESERVED;
 "SOURCE_UNIT_TYPES_ORDINARY",SOURCE_UNIT_TYPES_ORDINARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNIT PERSISTENCE VERIFIED] %s\n%!" name)source_unit_persistence_theorems;;
