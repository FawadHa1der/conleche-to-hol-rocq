(* Exact singleton capability metadata and an executed zero-field
   constructor determine the whole stored nullary field table. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_signature;;
open Source_stored_ctor_field_length;;
open Source_ctor_eta_shape;;
let SOURCE_STORED_SINGLE_NULLARY_FIELDS = prove
 (`!S D env m n former caps j cv phi params fs.
   SetTheory S /\ source_lfpTableShape D /\ m<source_lfpMembers D /\
   source_lfpFormerEntry D env m n former caps /\ LENGTH(caps_ctors caps)=1 /\
   source_lfpCtorDomain S D m j cv 0 /\ source_lfpCtorRawSyntax cv /\
   source_lfpParamSat S D phi params /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   source_lfpFields D m=[[]] /\ j=0 /\ fs:kexpr list=[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_lfpFields D m)=1` ASSUME_TAC THENL
   [MP_TAC(SPEC `m:num`(CONJUNCT2(REWRITE_RULE[SOURCE_LFP_TABLE_SHAPE]
      (ASSUME `source_lfpTableShape D`)))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_LFP_FORMER_ENTRY]
      (ASSUME `source_lfpFormerEntry D env m n former caps`)) THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?only:kexpr list. source_lfpFields D m=[only]`
    (X_CHOOSE_TAC `only:kexpr list`) THENL
   [MP_TAC(ASSUME `LENGTH(source_lfpFields D m)=1`) THEN
    REWRITE_TAC[ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `j=0 /\ fs:kexpr list=only` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SINGLE_FIELD_INDEX THEN
    ACCEPT_TAC(REWRITE_RULE[ASSUME `source_lfpFields D m=[only]`]
      (ASSUME `source_nthOption(source_lfpFields D m)j=SOME fs`));ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=0` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`0`;
      `phi:kname->num`;`params:num->V`;`source_lfpCarrier S D phi params`;`fs:kexpr list`]
      SOURCE_LFP_CTOR_FIELDS_LENGTH) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ASM_MESON_TAC[LENGTH_EQ_NIL]);;
let source_stored_single_nullary_shape_theorems=[
 "SOURCE_STORED_SINGLE_NULLARY_FIELDS",SOURCE_STORED_SINGLE_NULLARY_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED SINGLE NULLARY SHAPE VERIFIED] %s\n%!" name)source_stored_single_nullary_shape_theorems;;
