(* Apply the generated minor to the unchanged normalized field payload,
   using only the original result index bounds for semantic reading. *)
open Con_leche;;
open Source_normalized_minor;;
open Source_reading_telescope;;
let SOURCE_NORMALIZED_GENERATED_MINOR_READING = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho result branch xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\ source_fvarRange result<=base+j+n /\ source_bvarBound result=0 /\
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
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`base+j`;`result:kexpr`]SOURCE_READ_CLOSE_TELESCOPE_BOUNDS) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAMES_ERASE;ADD_ASSOC]);;
let source_normalized_minor_reading_theorems=["SOURCE_NORMALIZED_GENERATED_MINOR_READING",SOURCE_NORMALIZED_GENERATED_MINOR_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMALIZED MINOR READING VERIFIED] %s\n%!" name)source_normalized_minor_reading_theorems;;
