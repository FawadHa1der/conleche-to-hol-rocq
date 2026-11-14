(* Closure of the original generated prefix, obtained from the exact
   source prefix loop and the original declaration/walked signatures. *)
open Con_leche;;
open Source_generated_minor_closure;;
open Source_prefix_entries;;
open Source_prefix_read_bounds;;
let SOURCE_GENERATION_CLOSED = new_definition
 `source_generationClosed g <=>
   ALL(\e. source_bvarBound e=0)(MAP source_fvarTypeD(source_genParams g)) /\
   (!s key. s<LENGTH(source_genSlots g) /\ source_getDefault(source_genSlots g)s source_defaultSlot=SourceMotive key ==>
    source_bvarBound(source_getDefault(source_genFormerTys g)
     (LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i. i)s)))(EBVar 0))=0) /\
   (!c. ALL(\e. source_bvarBound e=0)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
   (!c x. MEM x(source_getDefault(source_genCtors g)c []) ==>
     source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0)`;;
let SOURCE_PREFIX_SLOT_BVAR_CLOSED = prove
 (`!g s ty. source_generationClosed g /\ s<LENGTH(source_genSlots g) /\
   source_prefixSlotType g s=SOME ty ==> source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATION_CLOSED] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `key:source_class_key` ASSUME_TAC)
   (X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `ctor:kname`(X_CHOOSE_THEN `ihs:(num#num)list` ASSUME_TAC)))
   (ISPEC `source_getDefault(source_genSlots g)s source_defaultSlot`(cases "source_class_slot")) THEN
  UNDISCH_TAC `source_prefixSlotType g s=SOME ty` THEN
  ASM_REWRITE_TAC[SOURCE_PREFIX_SLOT_TYPE;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME] THENL
   [DISCH_TAC THEN MATCH_MP_TAC SOURCE_MOTIVE_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[
      `g:source_class_gen`;
      `LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i:num. i)s))`;
      `source_genNumParams g+s`] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC SOURCE_MINOR_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[
      `g:source_class_gen`;`c:num`;`x:source_class_ctor`;`source_genNumParams g+s`] THEN
    ASM_MESON_TAC[SOURCE_FIND_SOME]]);;
let SOURCE_PREFIX_BVAR_CLOSED = prove
 (`!g pre. source_prefixBinders g=SOME pre /\ source_generationClosed g ==>
   ALL(\e. source_bvarBound e=0)pre`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_CLOSED];ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL[
   `list_of_seq(\i:num. i)(LENGTH(source_genSlots g))`;`source_prefixSlotType g`;
   `bs:kexpr list`;`\e. source_bvarBound e=0`]SOURCE_OPTION_MAPM_ALL) THEN
  ASM_REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PREFIX_SLOT_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`x:num`] THEN
  ASM_MESON_TAC[]);;
let SOURCE_GENERATED_PREFIX_READING_FRAMES = prove
 (`!r env g k rc incoming c cv pre. source_genPrefix g=pre /\
   source_prefixBinders g=SOME pre /\ source_generationClosed g /\
   source_classRecTyOk r env g k rc incoming c=INR cv ==>
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CHECKED_PREFIX_READING_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `incoming:constant_val`;`c:num`;`cv:constant_val`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PREFIX_BVAR_CLOSED]);;
let source_generated_prefix_closure_theorems=[
 "SOURCE_PREFIX_SLOT_BVAR_CLOSED",SOURCE_PREFIX_SLOT_BVAR_CLOSED;
 "SOURCE_PREFIX_BVAR_CLOSED",SOURCE_PREFIX_BVAR_CLOSED;
 "SOURCE_GENERATED_PREFIX_READING_FRAMES",SOURCE_GENERATED_PREFIX_READING_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED PREFIX CLOSURE VERIFIED] %s\n%!" name)source_generated_prefix_closure_theorems;;
