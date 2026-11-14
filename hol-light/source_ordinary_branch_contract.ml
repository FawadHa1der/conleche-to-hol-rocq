(* Ordinary minor result membership on the unchanged normalized carrier
   fields, expressed through the source motive and installed constant head. *)
open Con_leche;;
open Source_ordinary_normalized;;
open Source_ordinary_conclusion_reading;;
let SOURCE_NORMALIZED_ORDINARY_BRANCH = prove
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
    (st_app S(spine_apps S(interp S cval env(source_readAt(base+j)(source_motVar g c))phi rho)
     (MAP(\e. interp S cval env(source_readAt((base+j)+source_ctorNumFields x)e)phi(source_consValues xs rho))
      (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs tail))))
     (spine_apps S(source_projectionHead S cval env phi(cv_name(source_ctorVal x))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (APPEND(MAP(\e. interp S cval env(source_readAt(base+j)e)phi rho)
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))xs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=source_ctorNumFields x` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(nds:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`g:source_class_gen`;`c:num`;`x:source_class_ctor`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;
    `tail:kexpr`;`ws:kexpr list`;`rho:num->V`;`ty:kexpr`;`branch:V`;`xs:V list`]SOURCE_ORDINARY_NORMALIZED_MINOR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`base+j`;`fvs:kexpr list`;`tail:kexpr`;`xs:V list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_ORDINARY_CONCLUSION_READING) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_PROJECTION_HEAD_RHO;ADD_ASSOC] THEN MESON_TAC[]);;
let source_ordinary_branch_contract_theorems=["SOURCE_NORMALIZED_ORDINARY_BRANCH",SOURCE_NORMALIZED_ORDINARY_BRANCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY BRANCH CONTRACT VERIFIED] %s\n%!" name)source_ordinary_branch_contract_theorems;;
