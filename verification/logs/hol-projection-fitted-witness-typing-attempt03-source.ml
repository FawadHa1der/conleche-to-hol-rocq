(* The raw constructor witness supplies the selected field's grading and
   membership. Only source-used earlier fields must equal their projections;
   no independent field-typing premise is required by this composition. *)
open Con_leche;;
open Source_syntax;;
open Source_list_inst;;
open Source_block_telescope;;
open Source_defeq_body;;
open Source_hole_spines;;
open Source_context;;
open Source_member_holes;;
open Source_ctor_field_spine;;
open Source_slot_prefix_count;;
open Source_former_parameters;;
open Source_projection_reading;;
open Source_projection_nonpoint_bodies;;
open Source_projection_raw_witness_field;;
open Source_projection_witness_typing;;
let SOURCE_PROJECTION_TAKE_APPEND = prove
 (`!ps:A list. !xs i. source_take(LENGTH ps+i)(APPEND ps xs)=
   APPEND ps(source_take i xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;ADD_CLAUSES;
    SOURCE_TAKE;NOT_SUC;SUC_SUB1]);;
let SOURCE_STRUCT_PROJECTION_FITTED_WITNESS_TYPING = prove
 (`!S cval env phi base rho t np nf cty bodies i ds raw tail fs result ps major xs.
   source_structProjBodies t np nf cty=SOME bodies /\ i<nf /\
   LENGTH(ps:V list)=np /\ LENGTH(xs:V list)=nf /\
   source_stripPis(np+i)cty=SOME(ds,EForall raw tail) /\
   source_mkPis fs result=cty /\ source_nthOption fs(np+i)=SOME raw /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   GradedDenoted S cval env cty phi base /\
   source_spineFit S cval env phi base fs(APPEND ps xs) /\
   (!j. j<i ==> ?entry. Env_findProj env t j=SOME entry) /\
   (!j. j<i /\ source_structUsedLater cty np j ==>
     st_field S(SUC j)major=EL j xs) /\
   EL i xs=st_field S(SUC i)major ==>
   GradedDenoted S cval env(source_getDefault bodies i(EBVar 0))phi
     (source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env(source_getDefault bodies i(EBVar 0))phi
     (source_projectionBodyRho ps major rho)) /\
   st_mem S(st_field S(SUC i)major)
     (interp S cval env(source_getDefault bodies i(EBVar 0))phi
       (source_projectionBodyRho ps major rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `np+i<LENGTH(fs:kexpr list) /\ EL(np+i)fs=raw`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_take(np+i)(APPEND(ps:V list)xs)=APPEND ps(source_take i xs)`
   ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(ps:V list)=np`);SOURCE_PROJECTION_TAKE_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `EL(np+i)(APPEND(ps:V list)xs)=EL i xs` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(ps:V list)=np`);SOURCE_FIELD_APPEND_INDEX];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`base:num->V`;
    `source_projectionBodyRho(ps:V list)(major:V)(rho:num->V)`;
    `fs:kexpr list`;`result:kexpr`;`APPEND(ps:V list)xs`;`np+i`]
    SOURCE_PROJECTION_RAW_WITNESS_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CONS_VALUES_APPEND;SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  (fun goal -> print_endline "FITTED_RAW_FACTS_OBTAINED"; ALL_TAC goal) THEN
  SUBGOAL_THEN `i<=LENGTH(xs:V list)` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_take i(xs:V list))=i` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  (fun goal -> print_endline "FITTED_PREFIX_LENGTH_OBTAINED"; ALL_TAC goal) THEN
  SUBGOAL_THEN `!j. j<i /\ source_structUsedLater cty np j ==>
    st_field S(SUC j)major=EL j(source_take i(xs:V list))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_TAKE_ENTRY] THEN
    (fun goal -> print_endline "FITTED_PREFIX_AGREEMENT_RESIDUAL"; print_goal goal; NO_TAC goal);ALL_TAC] THEN
  (fun goal -> print_endline "FITTED_USED_AGREEMENT_OBTAINED"; ALL_TAC goal) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`t:kname`;`np:num`;`nf:num`;`cty:kexpr`;
    `bodies:kexpr list`;`i:num`;`ds:kexpr list`;`raw:kexpr`;`tail:kexpr`;
    `fs:kexpr list`;`result:kexpr`;`ps:V list`;`major:V`;`source_take i(xs:V list)`;
    `EL i(xs:V list)`]SOURCE_STRUCT_PROJECTION_WITNESS_TYPING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_HAS_FVAR] THEN
    (fun goal -> print_endline "FITTED_WITNESS_RESIDUAL"; print_goal goal; NO_TAC goal);
    REWRITE_TAC[]]);;
let source_projection_fitted_witness_typing_theorems=[
 "SOURCE_PROJECTION_TAKE_APPEND",SOURCE_PROJECTION_TAKE_APPEND;
 "SOURCE_STRUCT_PROJECTION_FITTED_WITNESS_TYPING",SOURCE_STRUCT_PROJECTION_FITTED_WITNESS_TYPING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION FITTED WITNESS TYPING VERIFIED] %s\n%!" name)source_projection_fitted_witness_typing_theorems;;
