(* The finite stored-state cover determines the backing datum and member
   of a named inductive. Choice selects an existing record; all semantic
   and syntax properties are then recovered from that record. *)
open Con_leche;;
open Source_stored_group_selection;;
open Source_stored_lfp_names;;
let SOURCE_STORED_DATUM = new_definition
 `source_storedDatum blocks n = @D. MEM D blocks /\ MEM n(source_lfpNames D)`;;
let SOURCE_STORED_DATUM_SELECTED = prove
 (`!env blocks n cv caps. source_lfpFormerCover env blocks /\
   Env_find env n=SOME(CIIndAll cv caps) ==>
   MEM(source_storedDatum blocks n)blocks /\
   MEM n(source_lfpNames(source_storedDatum blocks n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_COVER] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_STORED_DATUM] THEN CONV_TAC SELECT_CONV THEN
  ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let SOURCE_STORED_DATUM_FORMER = prove
 (`!S env cval blocks n cv caps.
   source_lfpFormerState S env cval blocks /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   let D=source_storedDatum blocks n in let m=source_lfpMember D n in
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
   m<source_lfpWidth D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_LFP_FORMER_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`blocks:source_lfp_datum list`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_STORED_DATUM_SELECTED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_storedDatum blocks n`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerRecord S(source_storedDatum blocks n)env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP;SOURCE_LFP_LEVEL_PARAMS_LOOKUP]);;
let SOURCE_STORED_DATUM_SUPPORTED = prove
 (`!S env cval blocks n cv caps.
   source_lfpSupportedState S env cval blocks /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   let D=source_storedDatum blocks n in let m=source_lfpMember D n in
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
   m<source_lfpWidth D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D /\
   source_lfpConstructorDomains S D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_LFP_SUPPORTED_STATE;
    SOURCE_LFP_READING_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_DATUM_FORMER) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_NAME_COVERAGE]);;
let source_stored_datum_choice_theorems=[
 "SOURCE_STORED_DATUM_SELECTED",SOURCE_STORED_DATUM_SELECTED;
 "SOURCE_STORED_DATUM_FORMER",SOURCE_STORED_DATUM_FORMER;
 "SOURCE_STORED_DATUM_SUPPORTED",SOURCE_STORED_DATUM_SUPPORTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED DATUM CHOICE VERIFIED] %s\n%!" name)source_stored_datum_choice_theorems;;
