(* Recover each generated motive/minor binder from the actual prefix builder.
   The helper is definitionally the source loop body, including lookup failure. *)
open Con_leche;;
open Source_class_generate;;
open Source_hole_annotations;;
let SOURCE_PREFIX_SLOT_TYPE = new_definition
 `source_prefixSlotType g s=let d=source_genNumParams g+s in
  match source_getDefault(source_genSlots g)s source_defaultSlot with
   SourceMotive key -> let c=LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i. i)s)) in
    source_motiveTy g c d
   | SourceMinor c ctor ihs -> source_optionBind(source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c []))(\x.
    source_minorTy g c x d)`;;
let SOURCE_PREFIX_BINDERS_RUN = prove
 (`!g pre. source_prefixBinders g=SOME pre <=>
   ?bs. source_optionMapM(source_prefixSlotType g)(list_of_seq(\i. i)(LENGTH(source_genSlots g)))=SOME bs /\
    pre=APPEND(MAP source_fvarTypeD(source_genParams g))bs`,
  REWRITE_TAC[SOURCE_PREFIX_BINDERS;GSYM SOURCE_PREFIX_SLOT_TYPE;ETA_AX;SOURCE_OPTION_BIND_SOME;injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_PREFIX_BINDERS_LENGTH = prove
 (`!g pre. source_prefixBinders g=SOME pre ==>
   LENGTH pre=LENGTH(source_genParams g)+LENGTH(source_genSlots g)`,
  REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ]);;
let SOURCE_PREFIX_BINDER_ENTRY = prove
 (`!g pre s. source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) ==>
   source_prefixSlotType g s=SOME(EL(LENGTH(source_genParams g)+s)pre)`,
  REWRITE_TAC[SOURCE_PREFIX_BINDERS_RUN] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_genSlots g))`;`source_prefixSlotType g`;`bs:kexpr list`;`s:num`]SOURCE_OPTION_MAPM_EL) THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ;EL_APPEND;LENGTH_MAP;NOT_LT;LE_ADD;ADD_SUB2] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_LT;LE_ADD]);;
let SOURCE_PREFIX_MINOR_ENTRY = prove
 (`!g pre s c ctor ihs. source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs ==>
   ?x. source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
    source_minorTy g c x(source_genNumParams g+s)=SOME(EL(LENGTH(source_genParams g)+s)pre)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`]SOURCE_PREFIX_BINDER_ENTRY) THEN
  ASM_REWRITE_TAC[SOURCE_PREFIX_SLOT_TYPE;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME]);;
let source_prefix_entries_theorems=[
 "SOURCE_PREFIX_BINDERS_RUN",SOURCE_PREFIX_BINDERS_RUN;
 "SOURCE_PREFIX_BINDERS_LENGTH",SOURCE_PREFIX_BINDERS_LENGTH;
 "SOURCE_PREFIX_BINDER_ENTRY",SOURCE_PREFIX_BINDER_ENTRY;
 "SOURCE_PREFIX_MINOR_ENTRY",SOURCE_PREFIX_MINOR_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX ENTRIES VERIFIED] %s\n%!" name)source_prefix_entries_theorems;;
