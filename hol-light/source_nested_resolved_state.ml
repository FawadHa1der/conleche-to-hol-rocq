(* State preservation follows actual prior-supported callback syntax,
   independently of the existence of any related semantic valuations. *)
open Con_leche;;
open Source_nested_state_preservation;;
open Source_resolution_syntax;;
let SOURCE_NEST_FIELDS_RESOLVED_STATE = prove
 (`!n prior rec P prog base j cur st ks fs body st'.
   P st /\ source_constsResolve prior cur /\ (!dep e before q. P before /\ source_constsResolve prior e /\ rec prog dep 0 e before=INR q ==> P(SND(SND q))) /\
   source_nestFields rec prog base n j cur st=INR(ks,(fs,(body,st'))) ==> P st'`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve prior a0 /\ source_constsResolve prior a1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve prior(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  SUBGOAL_THEN `(P:source_nest_state->bool)(SND(SND(x:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`prior:kenv`;`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `P:source_nest_state->bool`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(x:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR]);;
let source_nested_resolved_state_theorems=["SOURCE_NEST_FIELDS_RESOLVED_STATE",SOURCE_NEST_FIELDS_RESOLVED_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED RESOLVED STATE VERIFIED] %s\n%!" name)source_nested_resolved_state_theorems;;
