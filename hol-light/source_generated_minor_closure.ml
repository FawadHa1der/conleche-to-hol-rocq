(* Loose-index closure of every generated induction hypothesis and minor,
   including recursive fields. No ordinary-field restriction is used here. *)
open Con_leche;;
open Source_generated_ih;;
open Source_generated_type_closure;;
open Source_table_scope;;
let SOURCE_IH_ROW_FIELD_BOUND = prove
 (`!x l. l<LENGTH(source_ihRows x) ==>
   FST(source_getDefault(source_ihRows x)l(0,(0,0)))<source_ctorNumFields x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_ihRows x)l(0,(0,0)))(source_ihRows x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`x:source_class_ctor`;`FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
    `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]SOURCE_IH_ROWS_MEMBER) THEN
  ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[]);;
let SOURCE_GET_DEFAULT_BVAR_CLOSED = prove
 (`!xs i fallback. ALL(\e. source_bvarBound e=0)xs /\ i<LENGTH xs ==>
   source_bvarBound(source_getDefault xs i fallback)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`xs:kexpr list`;`\e. source_bvarBound e=0`;`i:num`;`fallback:kexpr`]SOURCE_GET_DEFAULT_ALL) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_IH_BVAR_CLOSED = prove
 (`!g x d fvs ws l ty.
   LENGTH fvs=source_ctorNumFields x /\ LENGTH ws=source_ctorNumFields x /\
   ALL(\a. source_bvarBound a=0)fvs /\ ALL(\a. source_bvarBound a=0)ws /\
   l<LENGTH(source_ihRows x) /\ source_ihType g x d fvs ws l=SOME ty ==>
   source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(source_getDefault(source_ihRows x)l(0,(0,0)))<source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IH_ROW_FIELD_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_bvarBound(source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))=0 /\
   source_bvarBound(source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_GET_DEFAULT_BVAR_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`x:source_class_ctor`;`d:num`;`fvs:kexpr list`;`ws:kexpr list`;`l:num`;`ty:kexpr`]SOURCE_IH_TYPE_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(MAP source_fvarTypeD vs) /\ ALL(\a. source_bvarBound a=0)vs /\ source_bvarBound leaf=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[
      `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0)`;
      `d+source_ctorNumFields x+l`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TELESCOPE_BVAR_CLOSED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_BVARBOUND;ALL_APPEND;ALL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_DROP] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_APP_ARGS_BVAR_CLOSED];
    MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN ASM_REWRITE_TAC[]]);;
let SOURCE_MINOR_BVAR_CLOSED = prove
 (`!g c x d ty. source_minorTy g c x d=SOME ty /\
   source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0 /\
   ALL(\a. source_bvarBound a=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`ty:kexpr`]SOURCE_MINOR_TYPE_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
   (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(MAP source_fvarTypeD fvs) /\ ALL(\a. source_bvarBound a=0)fvs /\ source_bvarBound res=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[`source_ctorNumFields x`;`source_ctorDeclared x`;`d:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x /\ LENGTH ws=source_ctorNumFields x /\ ALL(\a. source_bvarBound a=0)ws` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;SOURCE_TARGET_PI_DOMS_LENGTH;SOURCE_TARGET_DOMAINS_BVAR_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)ihs` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL[
      `list_of_seq(\i:num. i)(LENGTH(source_ihRows x))`;`source_ihType g x d fvs ws`;
      `ihs:kexpr list`;`\a. source_bvarBound a=0`]SOURCE_OPTION_MAPM_ALL) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`l:num`;`ih:kexpr`] THEN REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_IH_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[
      `g:source_class_gen`;`x:source_class_ctor`;`d:num`;`fvs:kexpr list`;`ws:kexpr list`;`l:num`] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TELESCOPE_BVAR_CLOSED THEN ASM_REWRITE_TAC[ALL_APPEND] THEN
  MATCH_MP_TAC SOURCE_ORDINARY_RESULT_BVAR_CLOSED THEN ASM_REWRITE_TAC[]);;
let source_generated_minor_closure_theorems=[
 "SOURCE_IH_ROW_FIELD_BOUND",SOURCE_IH_ROW_FIELD_BOUND;
 "SOURCE_GET_DEFAULT_BVAR_CLOSED",SOURCE_GET_DEFAULT_BVAR_CLOSED;
 "SOURCE_IH_BVAR_CLOSED",SOURCE_IH_BVAR_CLOSED;
 "SOURCE_MINOR_BVAR_CLOSED",SOURCE_MINOR_BVAR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED MINOR CLOSURE VERIFIED] %s\n%!" name)source_generated_minor_closure_theorems;;
