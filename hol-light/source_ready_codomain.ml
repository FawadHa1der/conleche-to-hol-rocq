(* The accepted generation readiness record supplies all syntactic side
   conditions for the selected motive's actual result-universe reading. *)
open Con_leche;;
open Source_major_reading_bounds;;
open Source_motive_reading_values;;
let SOURCE_READY_SELECTED_CODOMAIN = prove
 (`!S cval env phi rho g c s xs fvs major indices value.
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))xs /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_spineFit S cval env phi(source_consValues xs rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)
    phi(source_consValues indices(source_consValues xs rho))) ==>
   st_mem S(st_app S(spine_apps S
     (interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues xs rho))indices)value)
    (st_typeU S(Level_eval phi(source_genElim g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_READY_SELECTED_MOTIVE_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_READY_SELECTED_MAJOR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues xs rho`;
    `g:source_class_gen`;`c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`;
    `interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues xs rho)`;
    `indices:V list`;`value:V`]SOURCE_GENERATED_MOTIVE_MEMBER_READING) THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_SELECTED_CODOMAIN_TYPE = prove
 (`!S cval env phi rho g c s xs fvs major indices value.
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))xs /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_spineFit S cval env phi(source_consValues xs rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)
    phi(source_consValues indices(source_consValues xs rho))) ==>
   st_IsTy S(st_app S(spine_apps S
     (interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues xs rho))indices)value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`c:num`;`s:num`;`xs:V list`;`fvs:kexpr list`;`major:kexpr`;`indices:V list`;`value:V`]SOURCE_READY_SELECTED_CODOMAIN) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let SOURCE_READY_SELECTED_PROOF_POINT = prove
 (`!S cval env phi rho g c s xs fvs major indices value proof.
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))xs /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_spineFit S cval env phi(source_consValues xs rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)
    phi(source_consValues indices(source_consValues xs rho))) /\
   Level_eval phi(source_genElim g)=0 /\
   st_mem S proof(st_app S(spine_apps S
     (interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues xs rho))indices)value) ==>
   proof=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`c:num`;`s:num`;`xs:V list`;`fvs:kexpr list`;`major:kexpr`;`indices:V list`;`value:V`]SOURCE_READY_SELECTED_CODOMAIN) THEN
  ASM_REWRITE_TAC[st_typeU] THEN ASM_MESON_TAC[ST_MEM_UNIV_ZERO]);;
let source_ready_codomain_theorems=[
 "SOURCE_READY_SELECTED_CODOMAIN",SOURCE_READY_SELECTED_CODOMAIN;
 "SOURCE_READY_SELECTED_CODOMAIN_TYPE",SOURCE_READY_SELECTED_CODOMAIN_TYPE;
 "SOURCE_READY_SELECTED_PROOF_POINT",SOURCE_READY_SELECTED_PROOF_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE READY CODOMAIN VERIFIED] %s\n%!" name)source_ready_codomain_theorems;;
