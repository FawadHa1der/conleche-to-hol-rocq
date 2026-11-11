(* The installed structural invariant used by the actual source checker.
   General block installation must establish the new formers' semantic laws. *)
open Con_leche;;
open Source_projection_persistence;;
open Source_unit_persistence;;
open Source_eta_persistence;;
open Source_basis_structure;;
open Source_basis_projection;;
let SOURCE_STRUCTURE_LAWS = new_definition
 `source_structureLaws S cval env <=> source_projectionNames env /\ source_projectionScoped env /\
   source_projectionTypes S cval env /\ source_projectionFields S cval env /\
   source_unitTypes S cval env /\ source_etaValues S cval env`;;
let SOURCE_STRUCTURE_LAWS_EMPTY = prove
 (`!S cval. source_structureLaws S cval Env_empty`,
  REWRITE_TAC[SOURCE_STRUCTURE_LAWS;SOURCE_PROJECTION_NAMES_EMPTY;SOURCE_PROJECTION_SCOPED;
   SOURCE_PROJECTION_TYPES_EMPTY;SOURCE_PROJECTION_FIELDS_EMPTY;SOURCE_UNIT_TYPES_EMPTY;SOURCE_ETA_VALUES_EMPTY;
   ENV_EMPTY;ENV_FINDPROJ;env_tables;find_proj;distinctness "option"]);;
let SOURCE_STRUCTURE_LAWS_FRESH = prove
 (`!S cval env ci w. source_structureLaws S cval env /\ Env_find env(ci_name ci)=NONE /\
   (!cv caps. ~(ci=CIIndAll cv caps)) /\ (!cv np nf. ~(ci=CICtor cv np nf)) ==>
   source_structureLaws S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCTURE_LAWS] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_NAMES_FRESH;
    REWRITE_TAC[SOURCE_PROJECTION_SCOPE_FRESH];
    MATCH_MP_TAC SOURCE_PROJECTION_TYPES_FRESH;
    MATCH_MP_TAC SOURCE_PROJECTION_FIELDS_FRESH;
    MATCH_MP_TAC SOURCE_UNIT_TYPES_NONIND;
    MATCH_MP_TAC SOURCE_ETA_VALUES_NONSTRUCT] THEN ASM_REWRITE_TAC[]);;
let SOURCE_STRUCTURE_LAWS_BASIS = prove
 (`!kind S cval env out. source_structureLaws S cval env /\ source_checkBasis env kind=INR out ==>
   source_structureLaws S(source_basisReading kind S cval)out`,
  REWRITE_TAC[SOURCE_STRUCTURE_LAWS] THEN MESON_TAC[SOURCE_BASIS_PROJECTION_NAMES;SOURCE_BASIS_PROJECTION_SCOPE;
   SOURCE_BASIS_PROJECTION_TYPES;SOURCE_BASIS_PROJECTION_FIELDS;SOURCE_BASIS_PRESERVES_UNIT;SOURCE_BASIS_PRESERVES_ETA]);;
let SOURCE_STRUCTURE_LAWS_ORDINARY = prove
 (`!S cval env cv value hint w. source_structureLaws S cval env /\ Env_find env(cv_name cv)=NONE ==>
   source_structureLaws S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
   source_structureLaws S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)) /\
   source_structureLaws S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIThm cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`w:(kname->num)->V`]SOURCE_STRUCTURE_LAWS_FRESH);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;`w:(kname->num)->V`]SOURCE_STRUCTURE_LAWS_FRESH);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;`w:(kname->num)->V`]SOURCE_STRUCTURE_LAWS_FRESH)] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let source_structure_invariant_theorems = [
 "SOURCE_STRUCTURE_LAWS_EMPTY",SOURCE_STRUCTURE_LAWS_EMPTY;
 "SOURCE_STRUCTURE_LAWS_FRESH",SOURCE_STRUCTURE_LAWS_FRESH;
 "SOURCE_STRUCTURE_LAWS_BASIS",SOURCE_STRUCTURE_LAWS_BASIS;
 "SOURCE_STRUCTURE_LAWS_ORDINARY",SOURCE_STRUCTURE_LAWS_ORDINARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURE INVARIANT VERIFIED] %s\n%!" name)source_structure_invariant_theorems;;
