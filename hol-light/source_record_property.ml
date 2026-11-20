(* Reusable record-property preservation for the actual nested traversal.
   The local constructor rule includes the executed crest and field walk;
   later instantiations construct it from concrete caller provenance. *)
open Con_leche;;
open Source_nf_execution;;
let SOURCE_NF_ALL = new_definition
 `source_nfAll (P:source_nest_ctor_nf->bool) st <=> ALL P(source_stateCtorNfs st)`;;
let SOURCE_NF_ALL_EMPTY = prove
 (`!P. source_nfAll P source_emptyNestState`,
  REWRITE_TAC[SOURCE_NF_ALL;SOURCE_NEST_EMPTY_STATE;SOURCE_STATECTORNFS;ALL]);;
let SOURCE_NF_ALL_REKEY = prove
 (`!P st keys active. source_nfAll P st ==>
   source_nfAll P(SourceNestState keys active(source_stateCtorNfs st))`,
  REWRITE_TAC[SOURCE_NF_ALL;SOURCE_STATECTORNFS]);;
let SOURCE_NF_ALL_RECORD = prove
 (`!P st entry. source_nfAll P st /\ P entry ==>
   source_nfAll P(SourceNestState(source_stateKeys st)(source_stateActive st)(APPEND(source_stateCtorNfs st)[entry]))`,
  REWRITE_TAC[SOURCE_NF_ALL;SOURCE_STATECTORNFS;ALL_APPEND;ALL]);;
let SOURCE_CTOR_RECORD_RULE = new_definition
 `source_ctorRecordRule P ctx r env prog hi us ds names holes cs <=>
   !cv nf fuel crest ty u st ks nds body st'.
    MEM(cv,nf)cs /\ source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
    P(source_nestCtorNf ctx prog hi us ds cv nds body)`;;
let SOURCE_CTOR_RECORD_RULE_TAIL = prove
 (`!P ctx r env prog hi us ds names holes h cs.
   source_ctorRecordRule P ctx r env prog hi us ds names holes(CONS h cs) ==>
   source_ctorRecordRule P ctx r env prog hi us ds names holes cs`,
  REWRITE_TAC[SOURCE_CTOR_RECORD_RULE;MEM] THEN MESON_TAC[]);;
let SOURCE_NEST_FIELDS_PROPERTY = prove
 (`!n rec P prog base j cur st ks fs body st'.
   source_nfAll P st /\
   (!dep e before q. source_nfAll P before /\ rec prog dep 0 e before=INR q ==>
      source_nfAll P(SND(SND q))) /\
   source_nestFields rec prog base n j cur st=INR(ks,(fs,(body,st'))) ==>
   source_nfAll P st'`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_nfAll P(SND(SND(x:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `P:source_nest_ctor_nf->bool`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(x:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR]);;
let source_record_property_theorems=[
 "SOURCE_NF_ALL_EMPTY",SOURCE_NF_ALL_EMPTY;
 "SOURCE_NF_ALL_REKEY",SOURCE_NF_ALL_REKEY;
 "SOURCE_NF_ALL_RECORD",SOURCE_NF_ALL_RECORD;
 "SOURCE_CTOR_RECORD_RULE_TAIL",SOURCE_CTOR_RECORD_RULE_TAIL;
 "SOURCE_NEST_FIELDS_PROPERTY",SOURCE_NEST_FIELDS_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORD PROPERTY VERIFIED] %s\n%!" name)source_record_property_theorems;;
