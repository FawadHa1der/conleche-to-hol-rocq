(* Actual stored signature membership supplies the logical value interfaces. *)
open Con_leche;;
open Source_axiom_pins;;
open Source_axiom_readings;;
open Source_propext_values;;
open Source_choice_values;;
let SOURCE_AXIOM_PIN_PARAMS = prove
 (`cv_lparams(toConstantVal source_iffIntroA)=[] /\ cv_lparams(toConstantVal source_iffRecA)=[uParamName] /\
   cv_lparams(toConstantVal source_nonemptyIntroA)=[uParamName] /\ cv_lparams(toConstantVal source_nonemptyRecA)=[uParamName]`,
  REWRITE_TAC[SOURCE_IFF_INTRO_A; SOURCE_IFF_REC_A; SOURCE_NONEMPTY_INTRO_A; SOURCE_NONEMPTY_REC_A; toConstantVal; cv_lparams]);;
let SOURCE_IFF_INTRO_TYPED = prove
 (`!S cval env phi. EnvModel_pred S env cval /\ Env_find env source_iffIntroName=SOME source_iffIntroA ==>
   st_mem S (source_axiomHead S cval env phi source_iffIntroName [])
    (source_iffIntroType S (source_axiomHead S cval env phi source_iffName []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_iffIntroName`;`source_iffIntroA`;
    `phi:kname->num`;`\i:num. (st_empty S:V)`;`[]:klevel list`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_IFF_INTRO_INSTANCE; SOURCE_IFF_INTRO_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[]);;
let SOURCE_IFF_REC_TYPED = prove
 (`!S cval env phi rules. EnvModel_pred S env cval /\
   Env_find env source_iffRecName=SOME(CIRec(toConstantVal source_iffRecA)4 4 rules) ==>
   st_mem S (source_axiomHead S cval env phi source_iffRecName [LZero])
    (source_iffRecType S (source_axiomHead S cval env phi source_iffName [])(source_axiomHead S cval env phi source_iffIntroName []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_iffRecName`;
    `CIRec(toConstantVal source_iffRecA)4 4 rules`;`phi:kname->num`;`\i:num. (st_empty S:V)`;`[LZero]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[toConstantVal; SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_IFF_REC_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[]);;
let SOURCE_NONEMPTY_INTRO_TYPED = prove
 (`!S cval env phi. EnvModel_pred S env cval /\ Env_find env source_nonemptyIntroName=SOME source_nonemptyIntroA ==>
   st_mem S (source_axiomHead S cval env phi source_nonemptyIntroName [LParam uParamName])
    (source_nonemptyIntroType S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])(phi uParamName))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_nonemptyIntroName`;`source_nonemptyIntroA`;
    `phi:kname->num`;`\i:num. (st_empty S:V)`;`[LParam uParamName]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_NONEMPTY_INTRO_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[]);;
let SOURCE_NONEMPTY_REC_TYPED = prove
 (`!S cval env phi rules. EnvModel_pred S env cval /\
   Env_find env source_nonemptyRecName=SOME(CIRec(toConstantVal source_nonemptyRecA)3 3 rules) ==>
   st_mem S (source_axiomHead S cval env phi source_nonemptyRecName [LParam uParamName])
    (source_nonemptyRecType S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])
     (source_axiomHead S cval env phi source_nonemptyIntroName [LParam uParamName])(phi uParamName))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_nonemptyRecName`;
    `CIRec(toConstantVal source_nonemptyRecA)3 3 rules`;`phi:kname->num`;`\i:num. (st_empty S:V)`;`[LParam uParamName]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[toConstantVal; SOURCE_AXIOM_PIN_PARAMS; LENGTH; SOURCE_NONEMPTY_REC_READING; SOURCE_AXIOM_HEAD_RHO] THEN MESON_TAC[]);;
let SOURCE_EQ_HEAD_LAW = prove
 (`!S env cval ci u phi A a b. EnvModel_pred S env cval /\ Env_find env eqName=SOME ci /\
   st_mem S A(st_typeU S (Level_eval phi u)) /\ st_mem S a A /\ st_mem S b A ==>
   st_app S (st_app S (st_app S (source_axiomHead S cval env phi eqName [u])A)a)b=st_eqv S a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_AXIOM_HEAD] THEN
  ASM_SIMP_TAC[INTERP_ECONST_SOME] THEN ASM_MESON_TAC[EM_EQ_LAW]);;
let SOURCE_PROPEXT_READING = prove
 (`!S cval env phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI ==>
   interp S cval env (cv_type source_propextA)phi rho=source_propextType S (source_axiomHead S cval env phi source_iffName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROPEXT_A; SOURCE_PROPEXT_TYPE; SOURCE_IFF_VALUE; cv_type; q_ap3; q_ap2;
    el 0 (CONJUNCTS interp); el 2 (CONJUNCTS interp); el 4 (CONJUNCTS interp); el 6 (CONJUNCTS interp);
    SOURCE_AXIOM_HEAD_RHO; LEVEL_EVAL; num_CONV `2`; ONE; vpush] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `A:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `B:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `h:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`eqCI`;`LSucc LZero`;`phi:kname->num`;
    `st_typeU S 0:V`;`A:V`;`B:V`] SOURCE_EQ_HEAD_LAW) THEN ASM_SIMP_TAC[LEVEL_EVAL; ST_TYPEU_MEM_TYPEU_SUCC]);;
let SOURCE_PROPEXT_STORED_MEMBER = prove
 (`!S cval env phi rho rules. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI /\
   Env_find env source_iffIntroName=SOME source_iffIntroA /\
   Env_find env source_iffRecName=SOME(CIRec(toConstantVal source_iffRecA)4 4 rules) ==>
   st_mem S (st_pt S)(interp S cval env (cv_type source_propextA)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_PROPEXT_READING] THEN
  MATCH_MP_TAC SOURCE_PROPEXT_MEMBER THEN MAP_EVERY EXISTS_TAC
   [`source_axiomHead S cval env phi source_iffIntroName []:V`;`source_axiomHead S cval env phi source_iffRecName [LZero]:V`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_IFF_INTRO_TYPED]; ASM_MESON_TAC[SOURCE_IFF_REC_TYPED]]);;
let SOURCE_CHOICE_STORED_MEMBER = prove
 (`!S cval env phi rho rules. SetTheory S /\ EnvModel_pred S env cval /\
   Env_find env source_nonemptyIntroName=SOME source_nonemptyIntroA /\
   Env_find env source_nonemptyRecName=SOME(CIRec(toConstantVal source_nonemptyRecA)3 3 rules) ==>
   st_mem S (source_choiceValue S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])(phi uParamName))
    (interp S cval env (cv_type source_choiceA)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHOICE_READING] THEN
  MATCH_MP_TAC SOURCE_CHOICE_MEMBER THEN MAP_EVERY EXISTS_TAC
   [`source_axiomHead S cval env phi source_nonemptyIntroName [LParam uParamName]:V`;
    `source_axiomHead S cval env phi source_nonemptyRecName [LParam uParamName]:V`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_NONEMPTY_INTRO_TYPED]; ASM_MESON_TAC[SOURCE_NONEMPTY_REC_TYPED]]);;
let source_axiom_members_theorems = [
 "SOURCE_AXIOM_PIN_PARAMS",SOURCE_AXIOM_PIN_PARAMS;
 "SOURCE_IFF_INTRO_TYPED",SOURCE_IFF_INTRO_TYPED;
 "SOURCE_IFF_REC_TYPED",SOURCE_IFF_REC_TYPED;
 "SOURCE_NONEMPTY_INTRO_TYPED",SOURCE_NONEMPTY_INTRO_TYPED;
 "SOURCE_NONEMPTY_REC_TYPED",SOURCE_NONEMPTY_REC_TYPED;
 "SOURCE_EQ_HEAD_LAW",SOURCE_EQ_HEAD_LAW;
 "SOURCE_PROPEXT_READING",SOURCE_PROPEXT_READING;
 "SOURCE_PROPEXT_STORED_MEMBER",SOURCE_PROPEXT_STORED_MEMBER;
 "SOURCE_CHOICE_STORED_MEMBER",SOURCE_CHOICE_STORED_MEMBER];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM MEMBERS VERIFIED] %s\n%!" name) source_axiom_members_theorems;;
