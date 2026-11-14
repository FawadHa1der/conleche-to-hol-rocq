(* Branch membership for normalized carrier fields follows from the actual
   field-normalization run and the original declared minor function type. *)
open Con_leche;;
open Source_normal_spine_equivalence;;
open Source_minor_values;;
open Source_open_field_frames;;
let SOURCE_NORMALIZED_MINOR_APPLY = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho result branch xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\
   st_mem S branch(interp S cval env(source_mkPis(source_readFields(base+j)(MAP source_fvarTypeD fvs))result)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
   st_mem S(spine_apps S branch xs)(interp S cval env result phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_MK_PIS_APPLY_MEMBER THEN
  EXISTS_TAC `source_readFields(base+j)(MAP source_fvarTypeD fvs)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`]
    SOURCE_NORMAL_SPINE_EQUIVALENCE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN ASM_REWRITE_TAC[]);;
let SOURCE_NORMALIZED_GENERATED_MINOR = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho result branch xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\ source_frame(base+j+n)result /\
   st_mem S branch(interp S cval env
    (source_readAt(base+j)(source_closeTelescope(MAP source_fvarTypeD fvs)(base+j)result))phi rho) /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
   st_mem S(spine_apps S branch xs)
    (interp S cval env(source_readAt(base+j+n)result)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_rawFieldFrames(base+j)(MAP source_fvarTypeD fvs) /\ LENGTH(fvs:kexpr list)=n`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES;SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`;
    `source_readAt(base+j+n)result`;`branch:V`;`xs:V list`]SOURCE_NORMALIZED_MINOR_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `st_mem S branch(interp S cval env
    (source_readAt(base+j)(source_closeTelescope(MAP source_fvarTypeD fvs)(base+j)result))phi rho)` THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`base+j`;`result:kexpr`]SOURCE_READ_CLOSE_TELESCOPE) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[ADD_ASSOC]);;
let source_normalized_minor_theorems=[
 "SOURCE_NORMALIZED_MINOR_APPLY",SOURCE_NORMALIZED_MINOR_APPLY;
 "SOURCE_NORMALIZED_GENERATED_MINOR",SOURCE_NORMALIZED_GENERATED_MINOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMALIZED MINOR VERIFIED] %s\n%!" name)source_normalized_minor_theorems;;
