(* Ordinary minor application preserves the original generated type while
   using the proved erased-annotation telescope reading. *)
open Con_leche;;
open Source_reading_telescope;;
open Source_ordinary_values;;
let SOURCE_ORDINARY_MINOR_APPLY_READING = prove
 (`!S cval env phi rho g c x d fvs res ws ty branch xs.
   SetTheory S /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_minorTy g c x d=SOME ty /\
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=d+LENGTH fvs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   st_mem S branch(interp S cval env(source_readAt d ty)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs ==>
   st_mem S(spine_apps S branch xs)
    (interp S cval env(source_readAt(d+LENGTH fvs)(source_ordinaryConclusion g c x fvs res))phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(source_ordinaryConclusion g c x fvs res)` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`]
      SOURCE_ORDINARY_MINOR_TYPE) THEN ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`d:num`;`source_ordinaryConclusion g c x fvs res`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`branch:V`;`xs:V list`]
    SOURCE_GENERATED_MINOR_APPLY_READING) THEN ASM_REWRITE_TAC[LENGTH_MAP]);;
let source_ordinary_minor_reading_theorems=["SOURCE_ORDINARY_MINOR_APPLY_READING",SOURCE_ORDINARY_MINOR_APPLY_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE ORDINARY MINOR READING VERIFIED] %s\n%!" name)source_ordinary_minor_reading_theorems;;
