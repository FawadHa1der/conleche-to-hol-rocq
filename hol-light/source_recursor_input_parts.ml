(* Every fitting recursor spine has the exact source prefix, index
   arguments and final major; this is derived from the typed input. *)
open Con_leche;;
open Source_recursor_input_fit;;
open Source_recursor_major_values;;
let SOURCE_RECURSOR_INPUT_PARTS = prove
 (`!g fvs major S cval env phi rho values.
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    st_mem S v(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)phi
      (source_consValues indices(source_consValues prefix rho)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list)+1` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_recursorFields g fvs major`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rho:num->V`;`values:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_READ_FIELDS_LENGTH;LENGTH_APPEND;LENGTH_MAP;LENGTH;GSYM ONE;ADD_ASSOC];ALL_TAC] THEN
  MP_TAC(ISPECL[`values:V list`;`LENGTH(source_genPrefix g)`;`LENGTH(fvs:kexpr list)`]SOURCE_LIST_PREFIX_INDICES_MAJOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`
   (X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`indices:V list`;`v:V`]SOURCE_RECURSOR_INPUT_FIT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_READY_RECURSOR_INPUT_PARTS = prove
 (`!g c fvs major S cval env phi rho values.
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    st_mem S v(spine_apps S(source_projectionHead S cval env phi
      (source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
      (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (APPEND(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`values:V list`]SOURCE_RECURSOR_INPUT_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`
   (X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`indices:V list`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`]SOURCE_READY_MAJOR_VALUE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_recursor_input_parts_theorems=[
 "SOURCE_RECURSOR_INPUT_PARTS",SOURCE_RECURSOR_INPUT_PARTS;
 "SOURCE_READY_RECURSOR_INPUT_PARTS",SOURCE_READY_RECURSOR_INPUT_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR INPUT PARTS VERIFIED] %s\n%!" name)source_recursor_input_parts_theorems;;
