(* Freshness of the concrete basis fold protects every previously resolved
   constant, including the heads recorded in projection tables. *)
open Con_leche;;
open Source_basis_native;;
open Source_basis_structure;;
open Source_projection_types;;
let SOURCE_BASIS_FRESH_OLD_NAMES = prove
 (`!ds env n. source_basisFresh ds env /\ ~(Env_find env n=NONE) ==>
   ALL(\ci. ~(ci_name ci=n))ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_FRESH;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ci_name h=n)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n_add h env` THEN
  ASM_REWRITE_TAC[n_add;ENV_FIND;env_consts;find_const] THEN ASM_MESON_TAC[ENV_FIND]);;
let SOURCE_BASIS_READING_UNTOUCHED = prove
 (`!kind S cval n phi. ALL(\ci. ~(ci_name ci=n))(source_basisDeclarations kind) ==>
   source_basisReading kind S cval n phi=cval n phi`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_READING;e_recVal;e_reflVal;e_eqVal;n_recVal;n_succVal;n_zeroVal;n_natVal;
   z_emptyVal;z_falseVal;q_soundVal;q_indVal;q_liftVal;q_mkVal;q_formerVal;extend_cval]);;
let SOURCE_BASIS_OLD_READING = prove
 (`!kind S cval env n phi. source_basisFresh(source_basisDeclarations kind)env /\ ~(Env_find env n=NONE) ==>
   source_basisReading kind S cval n phi=cval n phi`,
  MESON_TAC[SOURCE_BASIS_READING_UNTOUCHED;SOURCE_BASIS_FRESH_OLD_NAMES]);;
let SOURCE_BASIS_OLD_LOOKUP = prove
 (`!kind env out n. source_checkBasis env kind=INR out /\ ~(Env_find env n=NONE) ==> Env_find out n=Env_find env n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_FOLD_LOOKUP_OTHER THEN ASM_MESON_TAC[SOURCE_BASIS_FRESH_OLD_NAMES]);;
let SOURCE_BASIS_OLD_HEAD = prove
 (`!kind S cval env out n us phi. source_checkBasis env kind=INR out /\ ~(Env_find env n=NONE) ==>
   source_projectionHead S(source_basisReading kind S cval)out phi n us=source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find out n=Env_find env n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BASIS_OLD_LOOKUP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_HEAD;interp] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_OLD_READING THEN EXISTS_TAC `env:kenv` THEN ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN]);;
let source_basis_heads_theorems = [
 "SOURCE_BASIS_FRESH_OLD_NAMES",SOURCE_BASIS_FRESH_OLD_NAMES;
 "SOURCE_BASIS_READING_UNTOUCHED",SOURCE_BASIS_READING_UNTOUCHED;
 "SOURCE_BASIS_OLD_READING",SOURCE_BASIS_OLD_READING;
 "SOURCE_BASIS_OLD_LOOKUP",SOURCE_BASIS_OLD_LOOKUP;
 "SOURCE_BASIS_OLD_HEAD",SOURCE_BASIS_OLD_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BASIS HEADS VERIFIED] %s\n%!" name)source_basis_heads_theorems;;
