(* Candidate field fits recover every actual normalized source frame.
   The syntax bounds do not require membership in the true carrier. *)
open Con_leche;;
open Source_positivity_typed_field_origin;;
open Source_positivity_derivation_reading;;
open Source_positivity_telescope_shape;;
open Source_field_frames;;
open Source_open_field_frames;;
open Source_type_context;;
open Source_syntax;;
open Source_list_inst;;
open Source_field_checked;;
let SOURCE_RAW_FIELD_FRAMES_INDEXED = prove
 (`!fields d. (!i field. source_nthOption fields i=SOME field ==> source_frame(d+i)field) ==>
   source_rawFieldFrames d fields`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:kexpr`]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES];
    REMOVE_THEN "IH"(MP_TAC o SPEC `SUC d`) THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC[`i:num`;`field:kexpr`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC i`;`field:kexpr`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]]);;
let SOURCE_POS_FITTED_TELE_FRAMES = prove
 (`!S cval env phi r ctx prog base n cur ks nds body roots rho values.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosTele prog base n 0 cur ks nds body)roots /\
   source_framedTypeAt S cval env phi rho base cur /\
   source_spineFit S cval env phi rho(source_readFields base nds)values ==>
   source_rawFieldFrames base nds /\ LENGTH nds=n /\ source_frame(base+LENGTH nds)body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `base:num`;`n:num`;`0`;`cur:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
   `roots:source_pos_tree list`]SOURCE_POS_TELE_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RAW_FIELD_FRAMES_INDEXED THEN
    MAP_EVERY X_GEN_TAC[`i:num`;`field:kexpr`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`n:num`;`0`;`cur:kexpr`;
     `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`roots:source_pos_tree list`;`rho:num->V`;
     `values:V list`;`i:num`;`field:kexpr`]SOURCE_POS_TELE_TYPED_FIELD_ORIGIN) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    REWRITE_TAC[SOURCE_POS_TYPED_FIELD_ORIGIN] THEN
    DISCH_THEN(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `kind:source_nest_kind`
     (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base+i`;`0`;`raw:kexpr`;`kind:source_nest_kind`;
     `field:kexpr`;`children:source_pos_tree list`;`source_consValues(source_take i(values:V list))rho`]
      SOURCE_POS_FIELD_READING) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]];
    MP_TAC(SPECL[`n:num`;`cur:kexpr`;`base:num`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPEN_FIELD_FRAMES) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];SIMP_TAC[]]]);;
let source_positivity_fitted_telescope_frames_theorems=[
 "SOURCE_RAW_FIELD_FRAMES_INDEXED",SOURCE_RAW_FIELD_FRAMES_INDEXED;
 "SOURCE_POS_FITTED_TELE_FRAMES",SOURCE_POS_FITTED_TELE_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FITTED TELESCOPE FRAMES VERIFIED] %s\n%!" name)source_positivity_fitted_telescope_frames_theorems;;
