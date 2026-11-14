(* N2 equality commutes with actual source parameter substitution. The
   two sides may evaluate the parameter expressions differently; each is
   compared at its own substituted frame, preserving the actual syntax. *)
open Con_leche;;
open Source_container_index_agreement;;
open Source_field_parameter_values;;
let SOURCE_TELE_EQ_INSTANTIATED = prove
 (`!fs v d k S cval env phi rho rho'. source_rawTelescopeBounds d(SUC k)fs /\ source_bvarBound v=0 ==>
   (source_teleEq S cval env phi rho rho'(source_closedFields d k(source_instFields v k fs)) <=>
    source_teleEq S cval env phi
     (instE(interp S cval env(source_readAt d v)phi(shiftE k 0 rho))k rho)
     (instE(interp S cval env(source_readAt d v)phi(shiftE k 0 rho'))k rho')
     (source_closedFields d(SUC k)fs))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_FIELDS;SOURCE_CLOSED_FIELDS;SOURCE_TELE_EQ];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INST_FIELDS;SOURCE_CLOSED_FIELDS;SOURCE_TELE_EQ;
   SOURCE_CLOSE_INSTANTIATE;INTERP_INST;GSYM SOURCE_READ_AT] THEN
  SUBGOAL_THEN `!x:V.
   source_teleEq S cval env phi(vpush x rho)(vpush x rho')
      (source_closedFields d(SUC k)(source_instFields v(SUC k)t)) <=>
   source_teleEq S cval env phi
      (vpush x(instE(interp S cval env(source_readAt d v)phi(shiftE k 0 rho))k rho))
      (vpush x(instE(interp S cval env(source_readAt d v)phi(shiftE k 0 rho'))k rho'))
      (source_closedFields d(SUC(SUC k))t)` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`v:kexpr`;`d:num`;`SUC k`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`vpush x(rho:num->V)`;`vpush x(rho':num->V)`]) THEN
    ASM_REWRITE_TAC[SHIFTE_SUCC_PUSH_FUN;GSYM VPUSH_INSTE_FUN];ASM_MESON_TAC[]]);;
let SOURCE_INST_AFTER_VALUES = prove
 (`!xs a rho. instE a(LENGTH xs)(source_consValues xs rho)=source_consValues xs(vpush a rho)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL[`xs:V list`;`a:V`;`0`;`rho:num->V`]SOURCE_INST_CONS_VALUES) THEN
  REWRITE_TAC[ADD_CLAUSES;INSTE_ZERO_FUN]);;
let SOURCE_TELE_EQ_SPECIALIZED = prove
 (`!args fs d S cval env phi rho rho'.
   source_rawTelescopeBounds d(LENGTH args)fs /\ ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args ==>
   (source_teleEq S cval env phi rho rho'(source_closedFields d 0(source_specializeFields args fs)) <=>
    source_teleEq S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho')args)rho')
     (source_closedFields d(LENGTH args)fs))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS;MAP;SOURCE_CONS_VALUES;LENGTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_rawTelescopeBounds d(LENGTH(t:kexpr list))(source_instFields h(LENGTH t)fs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_FIELDS_BOUNDS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_instFields h(LENGTH(t:kexpr list))fs`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS;MAP;SOURCE_CONS_VALUES;LENGTH] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`h:kexpr`;`d:num`;`LENGTH(t:kexpr list)`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list))rho`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho')(t:kexpr list))rho'`]
   SOURCE_TELE_EQ_INSTANTIATED) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!sigma:num->V. shiftE(LENGTH(t:kexpr list))0
   (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)t)sigma)=sigma` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi sigma)(t:kexpr list)`;
     `sigma:num->V`]SOURCE_SHIFT_CONS_VALUES) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!sigma:num->V. instE(interp S cval env(source_readAt d h)phi sigma)(LENGTH(t:kexpr list))
   (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)t)sigma)=
   source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)t)
    (vpush(interp S cval env(source_readAt d h)phi sigma)sigma)` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi sigma)(t:kexpr list)`;
     `interp S cval env(source_readAt d h)phi sigma`;`sigma:num->V`]SOURCE_INST_AFTER_VALUES) THEN
    REWRITE_TAC[LENGTH_MAP];ASM_REWRITE_TAC[]]);;
let source_container_index_substitution_theorems=[
 "SOURCE_TELE_EQ_INSTANTIATED",SOURCE_TELE_EQ_INSTANTIATED;
 "SOURCE_INST_AFTER_VALUES",SOURCE_INST_AFTER_VALUES;
 "SOURCE_TELE_EQ_SPECIALIZED",SOURCE_TELE_EQ_SPECIALIZED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INDEX SUBSTITUTION VERIFIED] %s\n%!" name)source_container_index_substitution_theorems;;
