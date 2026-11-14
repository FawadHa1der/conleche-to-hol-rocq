(* Assemble generator-source closure from whole-list facts, using the exact
   motive rank and the source default behavior for out-of-range classes. *)
open Con_leche;;
open Source_generated_prefix_closure;;
open Source_class_normal_closure;;
open Source_motive_count;;
let SOURCE_DEFAULT_CTOR_TYPES_CLOSED = prove
 (`!css. ALL(ALL(\x. source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0))css ==>
   !c x. MEM x(source_getDefault css c []) ==>
    source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[ALL_EL;ALL_MEM]);;
let SOURCE_GENERATION_CLOSED_INPUTS = prove
 (`!g.
   ALL(\e. source_bvarBound e=0)(MAP source_fvarTypeD(source_genParams g)) /\
   ALL(\e. source_bvarBound e=0)(source_genFormerTys g) /\
   LENGTH(source_genFormerTys g)=LENGTH(source_classes(SourceClassRead(source_genSlots g)[])) /\
   ALL(\m. ALL(\e. source_bvarBound e=0)(source_majorArgs m))(source_genClasses g) /\
   ALL(ALL(\x. source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0))(source_genCtors g) ==>
   source_generationClosed g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GENERATION_CLOSED] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`s:num`;`key:source_class_key`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_GET_DEFAULT_BVAR_CLOSED THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_GENERATED_MOTIVE_RANK_BOUND THEN EXISTS_TAC `key:source_class_key` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_DEFAULT_CLASS_ARGS_CLOSED];
    ASM_MESON_TAC[SOURCE_DEFAULT_CTOR_TYPES_CLOSED]]);;
let source_generation_closed_inputs_theorems=[
 "SOURCE_DEFAULT_CTOR_TYPES_CLOSED",SOURCE_DEFAULT_CTOR_TYPES_CLOSED;
 "SOURCE_GENERATION_CLOSED_INPUTS",SOURCE_GENERATION_CLOSED_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATION CLOSED INPUTS VERIFIED] %s\n%!" name)source_generation_closed_inputs_theorems;;
