(* Transfer the actual generated selected body from a typed raw witness.
   Only earlier fields used by the source's dependency test must agree with
   the projected values; ignored earlier fields may differ arbitrarily. *)
open Con_leche;;
open Spine_model;;
open Source_hole_spines;;
open Source_member_holes;;
open Source_projection_reading;;
open Source_projection_nonpoint_bodies;;
open Source_projection_raw_reading;;
open Source_projection_used_prefix;;
let SOURCE_STRUCT_PROJECTION_WITNESS_TYPING = prove
 (`!S cval env phi rho t np nf cty bodies i ds raw tail fs result ps major witness field.
   source_structProjBodies t np nf cty=SOME bodies /\ i<nf /\ LENGTH(ps:V list)=np /\
   source_stripPis(np+i)cty=SOME(ds,EForall raw tail) /\ ~source_hasFvar raw /\
   source_mkPis fs result=cty /\ source_nthOption fs(np+i)=SOME raw /\
   (!j. j<i ==> ?entry. Env_findProj env t j=SOME entry) /\ LENGTH(witness:V list)=i /\
   (!j. j<i /\ source_structUsedLater cty np j ==> st_field S(SUC j)major=EL j witness) /\
   GradedDenoted S cval env raw phi(source_consValues witness(source_consValues ps(source_projectionBodyRho ps major rho))) /\
   st_IsTy S(interp S cval env raw phi(source_consValues witness(source_consValues ps(source_projectionBodyRho ps major rho)))) /\
   st_mem S field(interp S cval env raw phi(source_consValues witness(source_consValues ps(source_projectionBodyRho ps major rho)))) /\
   field=st_field S(SUC i)major ==>
   GradedDenoted S cval env(source_getDefault bodies i(EBVar 0))phi(source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env(source_getDefault bodies i(EBVar 0))phi(source_projectionBodyRho ps major rho)) /\
   st_mem S(st_field S(SUC i)major)
     (interp S cval env(source_getDefault bodies i(EBVar 0))phi(source_projectionBodyRho ps major rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `t:kname`;`np:num`;`nf:num`;`cty:kexpr`;`bodies:kexpr list`;`i:num`;`ds:kexpr list`;
    `raw:kexpr`;`tail:kexpr`;`ps:V list`;`major:V`]SOURCE_STRUCT_PROJECTION_RAW_READING) THEN
  ASM_REWRITE_TAC[SOURCE_CONS_VALUES_APPEND] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `fs:kexpr list`;`result:kexpr`;`np:num`;`i:num`;`raw:kexpr`;
    `source_projectionSpineValues S 0 i major`;`witness:V list`;
    `source_consValues(ps:V list)(source_projectionBodyRho ps major rho)`]
    SOURCE_PROJECTION_RAW_USED_READING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_PROJECTION_SPINE_VALUES_LENGTH] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SOURCE_PROJECTION_SPINE_VALUES_EL;ADD_CLAUSES];
    STRIP_TAC THEN ASM_MESON_TAC[]]);;
let source_projection_witness_typing_theorems=[
 "SOURCE_STRUCT_PROJECTION_WITNESS_TYPING",SOURCE_STRUCT_PROJECTION_WITNESS_TYPING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION WITNESS TYPING VERIFIED] %s\n%!" name)source_projection_witness_typing_theorems;;
