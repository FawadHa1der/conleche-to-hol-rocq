(* Exact runtime prefix substitution preserves grading at the same
   supplied values, including point-valued arguments. *)
open Con_leche;;
open Source_inst_spine_reading;;
let SOURCE_SPECIALIZED_RESULT_GRADED = prove
 (`!args e d S cval env phi rho xs.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH args+LENGTH xs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args ==>
   (GradedDenoted S cval env(source_closeN d(LENGTH xs)(source_specializeResult args(LENGTH xs)e))phi(source_consValues xs rho) <=>
   GradedDenoted S cval env(source_closeN d(LENGTH args+LENGTH xs)e)phi
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;LENGTH;ADD_CLAUSES;MAP;SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH;ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e)<=d /\
    source_bvarBound(source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e)<=LENGTH t+LENGTH xs` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_BOUND_INSTANTIATE THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;MAP;SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`e:kexpr`;`h:kexpr`;`d:num`;`LENGTH(t:kexpr list)+LENGTH(xs:V list)`]SOURCE_CLOSE_INSTANTIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`source_closeN d(SUC(LENGTH(t:kexpr list)+LENGTH(xs:V list)))e`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_readAt d h`;
    `LENGTH(t:kexpr list)+LENGTH(xs:V list)`;
    `source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho)`]GRADED_INST) THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  SUBGOAL_THEN `shiftE(LENGTH(t:kexpr list)+LENGTH(xs:V list))0
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=rho` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;`rho:num->V`]
     SOURCE_SHIFT_PARAMETER_FIELDS) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `instE(interp S cval env(source_readAt d h)phi rho)(LENGTH(t:kexpr list)+LENGTH(xs:V list))
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=
    source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)
      (vpush(interp S cval env(source_readAt d h)phi rho)rho))` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;
     `interp S cval env(source_readAt d h)phi rho`;`rho:num->V`]SOURCE_INSERT_PARAMETER_FIELDS) THEN
    REWRITE_TAC[LENGTH_MAP];ASM_REWRITE_TAC[]]);;
let SOURCE_INST_SPINE_GRADED = prove
 (`!xs e d S cval env phi rho.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH xs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)xs /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)xs ==>
   (GradedDenoted S cval env(source_readAt d(source_instSpine xs(LENGTH xs-1)e))phi rho <=>
   GradedDenoted S cval env(source_closeN d(LENGTH xs)e)phi
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)xs)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`xs:kexpr list`;`e:kexpr`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`[]:V list`]SOURCE_SPECIALIZED_RESULT_GRADED) THEN
  ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES;GSYM SOURCE_INST_SPINE_SPECIALIZE;GSYM SOURCE_READ_AT]);;
let source_inst_spine_grading_theorems=[
 "SOURCE_SPECIALIZED_RESULT_GRADED",SOURCE_SPECIALIZED_RESULT_GRADED;
 "SOURCE_INST_SPINE_GRADED",SOURCE_INST_SPINE_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INST SPINE GRADING VERIFIED] %s\n%!" name)source_inst_spine_grading_theorems;;
