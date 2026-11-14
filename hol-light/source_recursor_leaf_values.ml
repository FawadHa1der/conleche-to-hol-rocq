(* Exact generated index variables and the final major read their original
   ordered input values in the actual recursor result telescope. *)
open Con_leche;;
open Source_recursor_value;;
open Source_generated_arguments;;
open Source_reading_lift;;
let SOURCE_GENERATED_INDEX_VALUES = prove
 (`!g c d fvs major indices S cval env phi rho.
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH fvs ==>
   MAP(\v. interp S cval env(source_readAt(d+LENGTH fvs)v)phi(source_consValues indices rho))fvs=indices`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;
   `tail:kexpr`;`d:num`;`fvs:kexpr list`;`body:kexpr`;`indices:V list`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_OPEN_PIS_FIELD_VALUES) THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_INDICES_BELOW_MAJOR = prove
 (`!g c d fvs major indices v S cval env phi rho.
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH fvs ==>
   MAP(\x. interp S cval env(source_readAt(d+LENGTH fvs+1)x)phi(vpush v(source_consValues indices rho)))fvs=indices`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fvs:kexpr list`;`d+LENGTH(fvs:kexpr list)`;`[v:V]`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues indices rho`]SOURCE_BOUNDS_LIST_LIFT_READ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_GEN_MAJOR_VARIABLE_BOUNDS];ALL_TAC] THEN
  REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES;GSYM ONE;ADD_ASSOC] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`;`indices:V list`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_GENERATED_INDEX_VALUES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_READY_RECURSOR_RESULT_VALUES = prove
 (`!g c s fvs major prefix indices v S cval env phi rho.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH fvs ==>
   interp S cval env(source_recursorResult g c fvs major)phi
    (source_consValues(APPEND prefix(APPEND indices[v]))rho)=
   st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))
     phi(source_consValues prefix rho))indices)v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`LENGTH(source_genPrefix g)`;`source_motVar g c`;`APPEND(indices:V list)[v]`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`]SOURCE_BOUNDS_LIFT_READ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_READY_SELECTED_MOTVAR_BOUNDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES;ADD_ASSOC] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`;
   `indices:V list`;`v:V`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`]
    SOURCE_GENERATED_INDICES_BELOW_MAJOR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RECURSOR_RESULT;LENGTH_APPEND;LENGTH_MAP;LENGTH;SOURCE_CONS_VALUES_APPEND;
   SOURCE_CONS_VALUES;SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;MAP_APPEND;MAP;
   SPINE_APPS_APPEND;spine_apps;ADD_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_AT;ADD_ASSOC;ONE;ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ONE;ADD_ASSOC;ADD_CLAUSES;
   SUC_SUB1;SUB_SUC;SUB_0;SUB_REFL;vpush]);;
let source_recursor_leaf_values_theorems=[
 "SOURCE_GENERATED_INDEX_VALUES",SOURCE_GENERATED_INDEX_VALUES;
 "SOURCE_GENERATED_INDICES_BELOW_MAJOR",SOURCE_GENERATED_INDICES_BELOW_MAJOR;
 "SOURCE_READY_RECURSOR_RESULT_VALUES",SOURCE_READY_RECURSOR_RESULT_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR LEAF VALUES VERIFIED] %s\n%!" name)source_recursor_leaf_values_theorems;;
