(* The generated major type reads the actual named former at the original
   parameter values and the exact ordered index arguments. *)
open Con_leche;;
open Source_recursor_leaf_values;;
open Source_ready_result_bounds;;
open Source_projection_types;;
let SOURCE_GENERATED_MAJOR_VALUE = prove
 (`!g c d fvs major indices S cval env phi rho.
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH fvs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   interp S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho)=
   spine_apps S(source_projectionHead S cval env phi
     (source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
     (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (APPEND(MAP(\a. interp S cval env(source_readAt d a)phi rho)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
   `d:num`;`indices:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
   SOURCE_BOUNDS_LIST_LIFT_READ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`;`indices:V list`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
   SOURCE_GENERATED_INDEX_VALUES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_AT]) THEN
  ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;MAP_APPEND;
   SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_PROJECTION_HEAD_RHO]);;
let SOURCE_READY_MAJOR_VALUE = prove
 (`!g c fvs major indices S cval env phi rho.
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   LENGTH(indices:V list)=LENGTH fvs ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)phi(source_consValues indices rho)=
   spine_apps S(source_projectionHead S cval env phi
     (source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
     (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (APPEND(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GENERATED_MAJOR_VALUE THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_READY_CLASS_ARGUMENT_BOUNDS]);;
let source_recursor_major_values_theorems=[
 "SOURCE_GENERATED_MAJOR_VALUE",SOURCE_GENERATED_MAJOR_VALUE;
 "SOURCE_READY_MAJOR_VALUE",SOURCE_READY_MAJOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR MAJOR VALUES VERIFIED] %s\n%!" name)source_recursor_major_values_theorems;;
