(* Actual generated signature closure supplies the exact bounds needed
   for reading each prefix binder, without assumptions on erased annotations. *)
open Con_leche;;
open Source_reading_bounds;;
open Source_prefix_weakening;;
let SOURCE_FULL_PREFIX_READING_ENTRY = prove
 (`!pre S cval env phi rho xs i.
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\ i<LENGTH pre ==>
   source_fvarRange(EL i pre)<=i /\ source_bvarBound(EL i pre)=0 /\
   st_mem S(EL i xs)(interp S cval env(source_readAt(LENGTH pre)(EL i pre))phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`MAP source_eraseFVarTys pre`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`xs:V list`;`i:num`]SOURCE_FULL_PREFIX_ENTRY) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_ERASE;LENGTH_MAP;EL_MAP;SOURCE_ERASE_FRAME;SOURCE_READ_AT;SOURCE_ERASE_CLOSEN] THEN MESON_TAC[]);;
let SOURCE_CHECKED_PREFIX_READING_FRAMES = prove
 (`!r env g k rc incoming c cv pre. source_genPrefix g=pre /\
   ALL(\e. source_bvarBound e=0)pre /\
   source_classRecTyOk r env g k rc incoming c=INR cv ==>
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;`incoming:constant_val`;
    `c:num`;`cv:constant_val`]SOURCE_CLASS_REC_TY_GENERATED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`cv_type cv`]SOURCE_GEN_REC_TY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_CLOSED_PREFIX_READ_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`APPEND(MAP source_fvarTypeD fvs)[major]`;
    `mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(pre:kexpr list)+LENGTH fvs)major])`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(REWRITE_RULE[SOURCE_CLASS_CONST_RUN](ASSUME `source_classConstOk r env cv=INR T`)) THEN
  ASM_REWRITE_TAC[SOURCE_HAS_FVAR;LE_0;LE] THEN MESON_TAC[]);;
let SOURCE_CHECKED_PREFIX_READING_ENTRY = prove
 (`!r env g k rc incoming c cv pre S cval phi rho xs i.
   source_genPrefix g=pre /\ ALL(\e. source_bvarBound e=0)pre /\
   source_classRecTyOk r env g k rc incoming c=INR cv /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\ i<LENGTH pre ==>
   source_fvarRange(EL i pre)<=i /\ source_bvarBound(EL i pre)=0 /\
   st_mem S(EL i xs)(interp S cval env(source_readAt(LENGTH pre)(EL i pre))phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FULL_PREFIX_READING_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_PREFIX_READING_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `incoming:constant_val`;`c:num`;`cv:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_prefix_read_bounds_theorems=[
 "SOURCE_FULL_PREFIX_READING_ENTRY",SOURCE_FULL_PREFIX_READING_ENTRY;
 "SOURCE_CHECKED_PREFIX_READING_FRAMES",SOURCE_CHECKED_PREFIX_READING_FRAMES;
 "SOURCE_CHECKED_PREFIX_READING_ENTRY",SOURCE_CHECKED_PREFIX_READING_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX READ BOUNDS VERIFIED] %s\n%!" name)source_prefix_read_bounds_theorems;;
