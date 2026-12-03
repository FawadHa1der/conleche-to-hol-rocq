(* The actual root restoration at an arbitrary generated caller frame is
   the installed carrier frame. Its tail is the caller's exact dropped
   frame; no canonical-empty-tail or opaque readback equation is assumed. *)
open Con_leche;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Spine_model;;
open Source_partial_reading;;
open Source_member_holes;;
open Source_nest_context;;
open Source_nest_records;;
open Source_stored_lfp_data;;
open Source_stored_group_values;;
open Source_hole_closing;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_root_readback_identity;;
open Source_positivity_readback_context;;
open Source_fitted_installed_prefix;;
open Source_member_context;;
open Source_resolution_reading;;
let SOURCE_ACTUAL_ROOT_READBACK_VALUES = prove
 (`!S cval env phi ctx holes dt target values.
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   values=MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx) ==>
   source_posReadback S cval env phi ctx[]dt target=
   source_consValues(MAP(\n. spine_apps S(interp S cval env(EConst n(MAP LParam(source_ctxLps ctx)))phi target)values)
     (source_ctxNames ctx))(source_consValues values(source_dropFrame dt target))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `values=list_of_seq(\i. (target:num->V)(dt-1-i))(source_ctxNumParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`dt:num`;`target:num->V`]SOURCE_BOUND_PARAMETER_VALUES) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx)=
    list_of_seq(\i. (target:num->V)(dt-1-i))(source_ctxNumParams ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_READBACK;LENGTH;SOURCE_READBACK_FRAME;GSYM SOURCE_CONS_VALUES_APPEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LIST_EQ;LENGTH_APPEND;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ;LENGTH_MAP;SOURCE_HI_AT;ADD_CLAUSES] THEN
  (fun goal -> Printf.printf "[ROOT READBACK LIST GOAL] %s\n%!" (string_of_term(snd goal)); ALL_TAC goal) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i<source_ctxNumParams ctx` THENL
   [SUBGOAL_THEN `~(source_ctxNumParams ctx<=i)` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE];ALL_TAC] THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ;EL_APPEND;LENGTH_LIST_OF_SEQ;LENGTH_MAP;SOURCE_NEST_HOLE_IMG;
     SOURCE_PARTIAL_IMAGE;SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES];
    SUBGOAL_THEN `source_ctxNumParams ctx<=i /\ i-source_ctxNumParams ctx<LENGTH(source_ctxNames ctx)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_LT;SUB_ADD;LT_ADD_LCANCEL;ADD_SYM];ALL_TAC] THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ;EL_APPEND;LENGTH_LIST_OF_SEQ;LENGTH_MAP;EL_MAP;SOURCE_NEST_HOLE_IMG;
     SOURCE_PARTIAL_IMAGE;SOURCE_GET_DEFAULT;SOURCE_HI_AT;ADD_CLAUSES] THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF] THEN
    REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    REWRITE_TAC[GSYM(ASSUME `values=MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx)`)] THEN
    ASM_REWRITE_TAC[]] THEN
  (fun goal -> Printf.printf "[ROOT READBACK VALUES RESIDUAL] %s\n%!" (string_of_term(snd goal)); ALL_TAC goal));;
let SOURCE_ACTUAL_ROOT_READBACK_RETAINED = prove
 (`!S cval env next out phi ctx holes dt target.
   source_retainedNames cval env next out /\ ALL(source_resolved env)(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx ==>
   source_posReadback S next out phi ctx[]dt target=
    source_posReadback S cval env phi ctx[]dt target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx)=
    list_of_seq(\i. (target:num->V)(dt-1-i))(source_ctxNumParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`dt:num`;`target:num->V`]SOURCE_BOUND_PARAMETER_VALUES) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S next out(source_readAt dt a)phi target)(source_ctxParams ctx)=
    list_of_seq(\i. (target:num->V)(dt-1-i))(source_ctxNumParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`next:kname->(kname->num)->V`;
     `out:kenv`;`phi:kname->num`;`dt:num`;`target:num->V`]SOURCE_BOUND_PARAMETER_VALUES) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`holes:kexpr list`;`dt:num`;`target:num->V`;
   `list_of_seq(\i. (target:num->V)(dt-1-i))(source_ctxNumParams ctx)`]SOURCE_ACTUAL_ROOT_READBACK_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`holes:kexpr list`;`dt:num`;`target:num->V`;
   `list_of_seq(\i. (target:num->V)(dt-1-i))(source_ctxNumParams ctx)`]SOURCE_ACTUAL_ROOT_READBACK_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN BETA_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN
  ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_ACTUAL_ROOT_READBACK_FITTED = prove
 (`!S D cval env phi ctx holes dt target values.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpNames D=source_ctxNames ctx /\ source_lfpLparams D=source_ctxLps ctx /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   values=MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
    (source_dropFrame dt target)(source_lfpParams D)values ==>
   source_posReadback S cval env phi ctx[]dt target=
   source_lfpFrame S D(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
    (source_consValues values(source_dropFrame dt target))
    (source_lfpCarrier S D(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
     (source_consValues values(source_dropFrame dt target)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`holes:kexpr list`;`dt:num`;`target:num->V`;`values:V list`]SOURCE_ACTUAL_ROOT_READBACK_VALUES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FRAME] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LIST_EQ;LENGTH_MAP;SOURCE_MEMBER_HOLES_LENGTH;SOURCE_LFP_MEMBERS] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_MEMBER_HOLES_EL] THEN
  REWRITE_TAC[GSYM SOURCE_LFP_HOLE] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`MAP LParam(source_ctxLps ctx)`;`values:V list`;`target:num->V`;
   `source_dropFrame dt(target:num->V)`;`m:num`;`EL m(source_ctxNames ctx)`]SOURCE_LFP_INSTALLED_FITTED_PREFIX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpLparams D=source_ctxLps ctx`] THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]];
    ASM_REWRITE_TAC[ETA_AX]] THEN
  (fun goal -> Printf.printf "[ROOT READBACK FITTED RESIDUAL] %s\n%!" (string_of_term(snd goal)); ALL_TAC goal));;
let source_fitted_actual_root_readback_theorems=[
 "SOURCE_ACTUAL_ROOT_READBACK_VALUES",SOURCE_ACTUAL_ROOT_READBACK_VALUES;
 "SOURCE_ACTUAL_ROOT_READBACK_RETAINED",SOURCE_ACTUAL_ROOT_READBACK_RETAINED;
 "SOURCE_ACTUAL_ROOT_READBACK_FITTED",SOURCE_ACTUAL_ROOT_READBACK_FITTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED ACTUAL ROOT READBACK VERIFIED] %s\n%!" name)source_fitted_actual_root_readback_theorems;;
