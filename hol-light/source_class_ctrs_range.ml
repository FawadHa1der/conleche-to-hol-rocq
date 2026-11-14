(* Collecting generated constructor records preserves the checked range of
   both the original declaration and selected normalized type. *)
open Con_leche;;
open Source_class_signature_range;;
let SOURCE_CLASS_CTORS_TYPES_RANGE = prove
 (`!r env p tys rd ms c cs out n.
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0)cs /\
   ALL(\e. source_fvarRange e<=n)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   ALL(\e. source_fvarRange(source_nfType e)<=n)(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
   source_classCtorsOf r env p tys rd ms c cs=INR out ==>
   ALL(\x. source_fvarRange(source_ctorDeclared x)<=n /\ source_fvarRange(source_ctorWalked x)<=n)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTORS_OF] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL[`cs:(constant_val#num)list`;`source_classCtorOf r env p tys rd ms c`;`out:source_class_ctor list`;
    `\x. source_fvarRange(source_ctorDeclared x)<=n /\ source_fvarRange(source_ctorWalked x)<=n`]SOURCE_RESULT_MAPM_ALL) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`ca:constant_val#num`;`x:source_class_ctor`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASS_CTOR_SIGNATURES_RANGE THEN MAP_EVERY EXISTS_TAC[
   `r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_CLASSES_CTORS_TYPES_RANGE = prove
 (`!targets n r env p tys rd ms c out.
   ALL(\m. ALL(\ca. source_fvarRange(cv_type(FST ca))=0)(source_majorCtors m))targets /\
   (!i. ALL(\e. source_fvarRange e<=n)(source_majorArgs(source_getDefault ms i source_defaultMajor))) /\
   (!i. ALL(\e. source_fvarRange(source_nfType e)<=n)(source_majorNfs(source_getDefault ms i source_defaultMajor))) /\
   source_classesCtors r env p tys rd ms c targets=INR out ==>
   ALL(ALL(\x. source_fvarRange(source_ctorDeclared x)<=n /\ source_fvarRange(source_ctorWalked x)<=n))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_CLASS_CTORS_TYPES_RANGE]);;
let source_class_ctrs_range_theorems=[
 "SOURCE_CLASS_CTORS_TYPES_RANGE",SOURCE_CLASS_CTORS_TYPES_RANGE;
 "SOURCE_CLASSES_CTORS_TYPES_RANGE",SOURCE_CLASSES_CTORS_TYPES_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS CTRS RANGE VERIFIED] %s\n%!" name)source_class_ctrs_range_theorems;;
