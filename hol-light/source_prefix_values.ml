(* Recover the exact ordered parameter values beneath member holes. *)
open Con_leche;;
open Source_member_holes;;
open Source_ctor_return;;
let SOURCE_VALUES_SEQ = prove
 (`!xs:A list. list_of_seq(\i. EL i xs)(LENGTH xs)=xs`,
  GEN_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN SIMP_TAC[EL_LIST_OF_SEQ]);;
let SOURCE_CONS_VALUES_INDEX = prove
 (`!xs:V list. !rho i. i<LENGTH xs ==> source_consValues xs rho(LENGTH xs-1-i)=EL i xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`LENGTH(xs:V list)`;`\i. EL i(xs:V list)`;`rho:num->V`;`i:num`]SOURCE_CONS_VALUES_SEQ) THEN
  ASM_REWRITE_TAC[SOURCE_VALUES_SEQ]);;
let SOURCE_PREFIX_PARAMETER_VALUES = prove
 (`!values:V list. !extra rho np. LENGTH values=np ==>
   list_of_seq(\i. source_consValues extra(source_consValues values rho)((np+LENGTH extra)-1-i))np=values`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ;SOURCE_OFFSET_ADD] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[SOURCE_CONS_VALUES_OUTER] THEN
  ASM_MESON_TAC[SOURCE_CONS_VALUES_INDEX]);;
let source_prefix_values_theorems=[
 "SOURCE_VALUES_SEQ",SOURCE_VALUES_SEQ;
 "SOURCE_CONS_VALUES_INDEX",SOURCE_CONS_VALUES_INDEX;
 "SOURCE_PREFIX_PARAMETER_VALUES",SOURCE_PREFIX_PARAMETER_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX VALUES VERIFIED] %s\n%!" name)source_prefix_values_theorems;;
