(* Lower valuation bases do not change the actual primitive least fixed
   point. The proof uses the persisted constructor syntax/domain/result
   evidence and the unchanged stored operator fibre law. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_stored_base_fit;;
open Source_stored_base_frames;;
open Source_stored_lfp_state;;
open Source_stored_lfp_ctor_domains;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_results;;
open Source_ctor_access;;
let SOURCE_LFP_ALL_BASE_FIT = prove
 (`!S D env cval values phi base base' X m idx j xs.
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) /\ source_lfpParamSat S D phi(source_consValues values base') /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base))X /\ m<source_lfpWidth D ==>
   (source_lfpFit S D phi(source_consValues values base)X m idx j xs <=> source_lfpFit S D phi(source_consValues values base')X m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?fs:kexpr list. source_nthOption(source_lfpFields D m)j=SOME fs` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `fs:kexpr list`);ASM_REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `m<source_lfpMembers D` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpConstructorDomains S D env` THEN REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpCtorRawSyntax cv /\ source_lfpCtorResult D m j cv nf` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_LOOKUP];ASM_MESON_TAC[SOURCE_LFP_CTOR_RESULTS_LOOKUP]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_CTOR_BASE_FIT THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cv:constant_val`;`nf:num`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let SOURCE_LFP_OPERATOR_BASE = prove
 (`!S D env cval values phi base base' X m. SetTheory S /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) /\ source_lfpParamSat S D phi(source_consValues values base') /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base))X /\ m<source_lfpWidth D ==>
   source_lfpOperator D phi(source_consValues values base)X m=source_lfpOperator D phi(source_consValues values base')X m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCore S D /\ source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `!i. i<source_lfpWidth D ==> source_lfpIndexSpace S D phi(source_consValues values base)i=source_lfpIndexSpace S D phi(source_consValues values base')i` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_INDEX_SPACE_BASE];ALL_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base'))X` ASSUME_TAC THENL
   [REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[c_inTupleSpace];ALL_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base))
    (source_lfpOperator D phi(source_consValues values base)X) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base'))
    (source_lfpOperator D phi(source_consValues values base')X)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CORE;c_mapsTuple];ALL_TAC] THEN
  MATCH_MP_TAC C_FAMSPACEIN_EXT THEN MAP_EVERY EXISTS_TAC[`st_core S:V set_core`;`c_strictU(st_core S)(source_lfpLevel D phi)`;
    `source_lfpIndexSpace S D phi(source_consValues values base)m`] THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[c_inTupleSpace;c_famSpace];ASM_MESON_TAC[c_inTupleSpace;c_famSpace];ALL_TAC] THEN
  X_GEN_TAC `idx:V` THEN DISCH_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `st_core S:V set_core` THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN REWRITE_TAC[GSYM st_mem;GSYM st_app] THEN X_GEN_TAC `x:V` THEN
  SUBGOAL_THEN `st_mem S idx(source_lfpIndexSpace S D phi(source_consValues values base)m) /\
    st_mem S idx(source_lfpIndexSpace S D phi(source_consValues values base')m)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[st_mem];ALL_TAC] THEN
  SUBGOAL_THEN `!j xs. source_lfpFit S D phi(source_consValues values base)X m idx j xs <=> source_lfpFit S D phi(source_consValues values base')X m idx j xs` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_LFP_ALL_BASE_FIT THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_LFP_CORE;SOURCE_LFP_FIBRE]]);;
let SOURCE_LFP_CARRIER_BASE = prove
 (`!S D env cval values phi base base' m. SetTheory S /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) /\ source_lfpParamSat S D phi(source_consValues values base') /\ m<source_lfpMembers D ==>
   source_lfpCarrier S D phi(source_consValues values base)m=source_lfpCarrier S D phi(source_consValues values base')m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_CARRIER] THEN MATCH_MP_TAC C_LFPTUPLE_CONGR THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_INDEX_SPACE_BASE;SOURCE_LFP_FORMER_RECORD];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_OPERATOR_BASE THEN MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]]);;
let source_stored_base_carrier_theorems=[
 "SOURCE_LFP_ALL_BASE_FIT",SOURCE_LFP_ALL_BASE_FIT;
 "SOURCE_LFP_OPERATOR_BASE",SOURCE_LFP_OPERATOR_BASE;
 "SOURCE_LFP_CARRIER_BASE",SOURCE_LFP_CARRIER_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED BASE CARRIER VERIFIED] %s\n%!" name)source_stored_base_carrier_theorems;;
