(* A generated ordinary minor consumes the actual normalized carrier
   payload. Both its raw type and its result frame are derived from generation. *)
open Con_leche;;
open Source_ordinary_frames;;
open Source_normalized_minor;;
let SOURCE_ORDINARY_NORMALIZED_MINOR = prove
 (`!S cval env phi r ctx fuel prog base j g c x st ks nds body st' fvs tail ws rho ty branch xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)(source_ctorDeclared x) /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_nestFields(source_nestPos r env ctx fuel)prog base(source_ctorNumFields x)j(source_ctorDeclared x)st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(base+j)=SOME(fvs,tail) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_minorTy g c x(base+j)=SOME ty /\
   source_frame(base+j)(source_motVar g c) /\
   ALL(source_frame(base+j))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   st_mem S branch(interp S cval env(source_readAt(base+j)ty)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
   st_mem S(spine_apps S branch xs)
    (interp S cval env(source_readAt(base+j+source_ctorNumFields x)(source_ordinaryConclusion g c x fvs tail))phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)(base+j)(source_ordinaryConclusion g c x fvs tail)` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`base+j`;`fvs:kexpr list`;`tail:kexpr`;`ws:kexpr list`]
      SOURCE_ORDINARY_MINOR_TYPE) THEN ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ctorNumFields x`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`source_ctorDeclared x`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`;
    `source_ordinaryConclusion g c x fvs tail`;`branch:V`;`xs:V list`]SOURCE_NORMALIZED_GENERATED_MINOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `base+j+source_ctorNumFields x=(base+j)+source_ctorNumFields x` SUBST1_TAC THENL
   [REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ORDINARY_CONCLUSION_FRAME THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]);;
let source_ordinary_normalized_theorems=["SOURCE_ORDINARY_NORMALIZED_MINOR",SOURCE_ORDINARY_NORMALIZED_MINOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY NORMALIZED VERIFIED] %s\n%!" name)source_ordinary_normalized_theorems;;
