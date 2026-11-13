(* Eta metadata selects exactly one constructor and no result indices. *)
open Con_leche;;
open Source_former_eta_fresh;;
open Source_recorded_operator_bounds;;
let SOURCE_BLOCK_ETA_LAYOUT = prove
 (`!p m isRec. caps_eta(source_blockCapsAt p m isRec) ==>
   ?cv nf. source_ms_ctors(source_blockMemberAt p m)=[cv,nf] /\
    source_ms_nIdx(source_blockMemberAt p m)=0 /\ ~source_bs_isProp p /\ ~isRec /\
    caps_etaCtor(source_blockCapsAt p m isRec)=cv_name cv /\
    caps_etaParams(source_blockCapsAt p m isRec)=source_bs_nP p /\
    caps_etaFields(source_blockCapsAt p m isRec)=nf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`m:num`;`isRec:bool`]SOURCE_BLOCK_CAPS_ETA_CTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`FST(c:constant_val#num)`;`SND(c:constant_val#num)`] THEN
  ASM_REWRITE_TAC[PAIR] THEN UNDISCH_TAC `caps_eta(source_blockCapsAt p m isRec)` THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_CAPS;LET_DEF;LET_END_DEF;caps_eta;caps_etaCtor;caps_etaParams;caps_etaFields]);;
let SOURCE_SINGLE_FIELD_INDEX = prove
 (`!j (fs:kexpr list) fields. source_nthOption[fs]j=SOME fields ==> j=0 /\ fields=fs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT_SUC_LE;LE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EL;HD] THEN ASM_MESON_TAC[EL;HD]);;
let SOURCE_RECORDED_SINGLE_FIELDS = prove
 (`!ctx p outs m cv nf ks closed. m<LENGTH(source_ctxNames ctx) /\
   source_ms_ctors(source_blockMemberAt p m)=[cv,nf] /\
   source_getDefault outs m[]=[ks,closed] ==>
   source_recordedFields ctx p outs m=[source_readCtorFields(source_hiAt ctx 0)nf closed]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS;
    SOURCE_ZIP;MAP;FST;SND;SOURCE_HI_AT;ADD_CLAUSES]);;
let source_ctor_eta_shape_theorems=[
 "SOURCE_BLOCK_ETA_LAYOUT",SOURCE_BLOCK_ETA_LAYOUT;
 "SOURCE_SINGLE_FIELD_INDEX",SOURCE_SINGLE_FIELD_INDEX;
 "SOURCE_RECORDED_SINGLE_FIELDS",SOURCE_RECORDED_SINGLE_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ETA SHAPE VERIFIED] %s\n%!" name)source_ctor_eta_shape_theorems;;
