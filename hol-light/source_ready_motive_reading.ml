(* Accepted readiness supplies the actual selected former and motive bounds,
   including the source ordinal/slot relationship and total list defaults. *)
open Con_leche;;
open Source_generation_ready;;
open Source_prefix_reading_motives;;
let SOURCE_READY_FORMER_RANGE = prove
 (`!g c. source_generationReady g ==> source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_FVARRANGE]]);;
let SOURCE_READY_SELECTED_FORMER_CLOSED = prove
 (`!g c s. source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s ==>
   source_bvarBound(source_getDefault(source_genFormerTys g)c(EBVar 0))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_KEY) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN DISCH_THEN(X_CHOOSE_THEN `key:source_class_key` ASSUME_TAC) THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY;SOURCE_GENERATION_CLOSED] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`s:num`;`key:source_class_key`]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_SELECTED_MOTIVE_READING = prove
 (`!g c s S cval env phi rho xs. source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))xs ==>
   ?ty. source_motiveTy g c(LENGTH(source_genPrefix g))=SOME ty /\
    st_mem S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues xs rho))
     (interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READY_FORMER_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=source_genNumParams g+s)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_MAJOR_RANGES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`;`c:num`;`s:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_SELECTED_MOTIVE_READING) THEN
  UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LE_0]);;
let source_ready_motive_reading_theorems=[
 "SOURCE_READY_FORMER_RANGE",SOURCE_READY_FORMER_RANGE;
 "SOURCE_READY_SELECTED_FORMER_CLOSED",SOURCE_READY_SELECTED_FORMER_CLOSED;
 "SOURCE_READY_SELECTED_MOTIVE_READING",SOURCE_READY_SELECTED_MOTIVE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READY MOTIVE READING VERIFIED] %s\n%!" name)source_ready_motive_reading_theorems;;
