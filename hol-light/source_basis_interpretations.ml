(* Installing another fresh basis package preserves already constructed
   primitive values and their exact stored signatures. *)
open Con_leche;;
open Source_basis_heads;;
open Eq_iota_reduction;;
open Source_quot_reduction;;
let SOURCE_BASIS_EXISTING_CONSTANTS = prove
 (`!kind S cval env out. source_checkBasis env kind=INR out ==>
   (!n. ~(Env_find env n=NONE) ==> Env_find out n=Env_find env n) /\
   (!n phi. ~(Env_find env n=NONE) ==> source_basisReading kind S cval n phi=cval n phi)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_OLD_LOOKUP];
    MATCH_MP_TAC SOURCE_BASIS_OLD_READING THEN EXISTS_TAC `env:kenv` THEN ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN]]);;
let SOURCE_NAT_INTERPRETATION_BASIS = prove
 (`!kind S env cval out. NatInterpretation S env cval /\ source_checkBasis env kind=INR out ==>
   NatInterpretation S out(source_basisReading kind S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`kind:basis_kind`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]SOURCE_BASIS_EXISTING_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN UNDISCH_TAC `NatInterpretation S env cval` THEN
  REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_EQ_INTERPRETATION_BASIS = prove
 (`!kind S env cval out. EqInterpretation S env cval /\ source_checkBasis env kind=INR out ==>
   EqInterpretation S out(source_basisReading kind S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`kind:basis_kind`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]SOURCE_BASIS_EXISTING_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN UNDISCH_TAC `EqInterpretation S env cval` THEN
  REWRITE_TAC[EQ_INTERPRETATION] THEN STRIP_TAC THEN ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_QUOT_INTERPRETATION_BASIS = prove
 (`!kind S env cval out. QuotInterpretation S env cval /\ source_checkBasis env kind=INR out ==>
   QuotInterpretation S out(source_basisReading kind S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`kind:basis_kind`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]SOURCE_BASIS_EXISTING_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN UNDISCH_TAC `QuotInterpretation S env cval` THEN
  REWRITE_TAC[QUOT_INTERPRETATION] THEN STRIP_TAC THEN ASM_MESON_TAC[distinctness "option"]);;
let source_basis_interpretations_theorems = [
 "SOURCE_BASIS_EXISTING_CONSTANTS",SOURCE_BASIS_EXISTING_CONSTANTS;
 "SOURCE_NAT_INTERPRETATION_BASIS",SOURCE_NAT_INTERPRETATION_BASIS;
 "SOURCE_EQ_INTERPRETATION_BASIS",SOURCE_EQ_INTERPRETATION_BASIS;
 "SOURCE_QUOT_INTERPRETATION_BASIS",SOURCE_QUOT_INTERPRETATION_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BASIS INTERPRETATIONS VERIFIED] %s\n%!" name)source_basis_interpretations_theorems;;
