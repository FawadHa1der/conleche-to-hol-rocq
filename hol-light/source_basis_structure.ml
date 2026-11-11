(* The exact basis installer changes only the reserved sixteen names. Unitlike
   and structure eta laws for all previously installed user formers persist. *)
open Con_leche;;
open Source_basis_stage;;
open Source_basis_model;;
open Source_structure_transfer;;
let SOURCE_BASIS_RESERVED = prove
 (`!kind. ALL(\ci. MEM(ci_name ci)source_reservedBasisNames)(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;SOURCE_BASIS_NAMES;SOURCE_RESERVED_BASIS_NAMES;MEM]);;
let SOURCE_BASIS_FOLD_LOOKUP_OTHER = prove
 (`!ds env n. ALL(\ci. ~(ci_name ci=n))ds ==>
   Env_find(source_basisInstalled ds env)n=Env_find env n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_BASIS_INSTALLED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[n_add;ENV_FIND;env_consts;find_const]);;
let SOURCE_BASIS_LOOKUP_NONRESERVED = prove
 (`!kind env n. ~(MEM n source_reservedBasisNames) ==>
   Env_find(source_basisInstalled(source_basisDeclarations kind)env)n=Env_find env n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BASIS_FOLD_LOOKUP_OTHER THEN
  MP_TAC(SPEC `kind:basis_kind`SOURCE_BASIS_RESERVED) THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;
let SOURCE_BASIS_READING_NONRESERVED = prove
 (`!kind S cval n phi. ~(MEM n source_reservedBasisNames) ==> source_basisReading kind S cval n phi=cval n phi`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM;DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_READING;e_recVal;e_reflVal;e_eqVal;n_recVal;n_succVal;n_zeroVal;n_natVal;
   z_emptyVal;z_falseVal;q_soundVal;q_indVal;q_liftVal;q_mkVal;q_formerVal;extend_cval] THEN ASM_MESON_TAC[]);;
let SOURCE_BASIS_PRESERVES_UNIT = prove
 (`!kind S cval env out. source_unitTypes S cval env /\ source_checkBasis env kind=INR out ==>
   source_unitTypes S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_UNIT_TYPES_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_LOOKUP_NONRESERVED;SOURCE_BASIS_READING_NONRESERVED]);;
let SOURCE_BASIS_PRESERVES_ETA = prove
 (`!kind S cval env out. source_etaValues S cval env /\ source_checkBasis env kind=INR out ==>
   source_etaValues S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ETA_VALUES_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_LOOKUP_NONRESERVED;SOURCE_BASIS_READING_NONRESERVED]);;
let source_basis_structure_theorems = [
 "SOURCE_BASIS_RESERVED",SOURCE_BASIS_RESERVED;
 "SOURCE_BASIS_FOLD_LOOKUP_OTHER",SOURCE_BASIS_FOLD_LOOKUP_OTHER;
 "SOURCE_BASIS_LOOKUP_NONRESERVED",SOURCE_BASIS_LOOKUP_NONRESERVED;
 "SOURCE_BASIS_READING_NONRESERVED",SOURCE_BASIS_READING_NONRESERVED;
 "SOURCE_BASIS_PRESERVES_UNIT",SOURCE_BASIS_PRESERVES_UNIT;
 "SOURCE_BASIS_PRESERVES_ETA",SOURCE_BASIS_PRESERVES_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BASIS STRUCTURE VERIFIED] %s\n%!" name)source_basis_structure_theorems;;
