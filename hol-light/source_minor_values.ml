(* Extract branch-result membership from the actual generated minor's
   dependent function type. This supplies the case eliminator's branch law. *)
open Con_leche;;
open Source_hole_values;;
open Source_telescope_read;;
let SOURCE_PI_FIELDS_APPLY_MEMBER = prove
 (`!fs S cval env phi rho leaf f xs. SetTheory S /\
   st_mem S f(source_piFields S cval env phi rho fs leaf) /\
   source_spineFit S cval env phi rho fs xs ==>
   st_mem S(spine_apps S f xs)(leaf(source_consValues xs rho))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PI_FIELDS;SOURCE_SPINE_FIT] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[spine_apps;SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_PI_FIELDS] THEN STRIP_TAC THEN
  REWRITE_TAC[spine_apps;SOURCE_CONS_VALUES] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ST_APP_MEM_PIV_ALL]);;
let SOURCE_MK_PIS_APPLY_MEMBER = prove
 (`!fs S cval env phi rho body f xs. SetTheory S /\
   st_mem S f(interp S cval env(source_mkPis fs body)phi rho) /\
   source_spineFit S cval env phi rho fs xs ==>
   st_mem S(spine_apps S f xs)(interp S cval env body phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`\r. interp S cval env body phi r`;`f:V`;`xs:V list`]SOURCE_PI_FIELDS_APPLY_MEMBER) THEN
  ASM_REWRITE_TAC[SOURCE_PI_FIELDS_READING]);;
let SOURCE_GENERATED_MINOR_APPLY = prove
 (`!fs d body S cval env phi rho branch xs.
   SetTheory S /\ source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body /\
   st_mem S branch(interp S cval env(source_readAt d(source_closeTelescope fs d body))phi rho) /\
   source_spineFit S cval env phi rho(source_readFields d fs)xs ==>
   st_mem S(spine_apps S branch xs)
    (interp S cval env(source_readAt(d+LENGTH fs)body)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_MK_PIS_APPLY_MEMBER THEN
  EXISTS_TAC `source_readFields d fs` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_READ_CLOSE_TELESCOPE]);;
let source_minor_values_theorems=[
 "SOURCE_PI_FIELDS_APPLY_MEMBER",SOURCE_PI_FIELDS_APPLY_MEMBER;
 "SOURCE_MK_PIS_APPLY_MEMBER",SOURCE_MK_PIS_APPLY_MEMBER;
 "SOURCE_GENERATED_MINOR_APPLY",SOURCE_GENERATED_MINOR_APPLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MINOR VALUES VERIFIED] %s\n%!" name)source_minor_values_theorems;;
