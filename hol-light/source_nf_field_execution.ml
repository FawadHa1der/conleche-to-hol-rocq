(* The actual field traversal propagates execution witnesses from its
   recursive callbacks. New constructor records retain their full run. *)
open Con_leche;;
open Source_nf_execution;;
let SOURCE_NEST_FIELDS_EXECUTED = prove
 (`!n rec r env ctx prog base j cur st ks fs body st'.
   source_nfsExecuted r env ctx st /\
   (!dep e before q. source_nfsExecuted r env ctx before /\ rec prog dep 0 e before=INR q ==>
      source_nfsExecuted r env ctx(SND(SND q))) /\
   source_nestFields rec prog base n j cur st=INR(ks,(fs,(body,st'))) ==>
   source_nfsExecuted r env ctx st'`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_nfsExecuted r env ctx(SND(SND(x:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(x:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_NF_EXECUTION_CREATED = prove
 (`!r env ctx fuel prog hi us ds names holes cv nf crest ty u st ks nds body st'.
   source_nameNodup(cv_lparams cv) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   source_nfExecution r env ctx(source_nestCtorNf ctx prog hi us ds cv nds body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NF_EXECUTION] THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[]);;
let source_nf_field_execution_theorems=[
 "SOURCE_NEST_FIELDS_EXECUTED",SOURCE_NEST_FIELDS_EXECUTED;
 "SOURCE_NF_EXECUTION_CREATED",SOURCE_NF_EXECUTION_CREATED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF FIELD EXECUTION VERIFIED] %s\n%!" name)source_nf_field_execution_theorems;;
