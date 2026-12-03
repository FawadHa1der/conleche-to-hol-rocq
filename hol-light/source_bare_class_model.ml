(* The exact temporary environment constructed by source_classFeR. *)
open Con_leche;;
open Source_bare_rec_model;;
open Source_rec_callee_position;;
let SOURCE_CLASS_FER_DECLARATIONS = prove
 (`!cvs cls ms. LENGTH(cvs:constant_val list)=LENGTH(cls:num list) ==>
   MAP FST(MAP(\q. (FST q,source_majorNumIndices(source_getDefault ms(SND q)source_defaultMajor)))
     (source_zip cvs cls))=cvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM MAP_o;o_DEF;FST;ETA_AX] THEN
  MATCH_MP_TAC SOURCE_ZIP_LEFT THEN ASM_REWRITE_TAC[]);;
let SOURCE_CLASS_FER_MODEL = prove
 (`!S env cval w p ms cvs cls. SetTheory S /\ GradedEnvModel S env cval /\
   LENGTH(cvs:constant_val list)=LENGTH(cls:num list) /\ source_formersFresh env cvs /\
   source_formersReady S env cval w 0 cvs ==>
   GradedEnvModel S(source_classFeR p ms cvs cls env)(source_formerReadings cvs 0 w cval) /\
   GradedTransfer S cval env(source_formerReadings cvs 0 w cval)(source_classFeR p ms cvs cls env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cls:num list`;`ms:source_target_major list`]SOURCE_CLASS_FER_DECLARATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`MAP(\q. (FST q,source_majorNumIndices(source_getDefault ms(SND q)source_defaultMajor)))
    (source_zip(cvs:constant_val list)(cls:num list))`;`S:st_ops`;`env:kenv`;
    `cval:kname->(kname->num)->V`;`w:num->constant_val->(kname->num)->V`;`0`;`p:source_block_shape`]
    SOURCE_BARE_RECS_FOLD_MODEL) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_CLASS_FER]);;
let source_bare_class_model_theorems=[
 "SOURCE_CLASS_FER_DECLARATIONS",SOURCE_CLASS_FER_DECLARATIONS;
 "SOURCE_CLASS_FER_MODEL",SOURCE_CLASS_FER_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BARE CLASS MODEL VERIFIED] %s\n%!" name)source_bare_class_model_theorems;;
