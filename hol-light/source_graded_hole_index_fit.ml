(* The actual graded hole-headed leaf supplies its application slots and
   nonpoint result. Its dependent indices therefore fit the frozen
   telescope whenever the actual head inhabits that telescope. *)
open Con_leche;;
open Source_context;;
open Source_syntax;;
open Graded_kernel;;
open Source_type_context;;
open Source_hole_leaf_descent;;
open Source_typed_index_spine;;
open Source_hole_slots;;
open Source_nat_reduction;;
open Spine_model;;
let SOURCE_GRADED_HOLE_SPINE = prove
 (`!S cval env phi d leaf slot ty candidate values.
   getAppFn leaf=EFVar slot ty /\
   source_gradedTy S cval env phi candidate(source_readAt d leaf) /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) ==>
   spine_slots S(candidate(d-1-slot))values /\
   ~(spine_apps S(candidate(d-1-slot))values=st_pt S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d leaf=mkAppN(EBVar(d-1-slot))(MAP(source_readAt d)(getAppArgs leaf))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;ADD_CLAUSES];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs leaf)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`candidate:num->V`;`EBVar(d-1-slot)`]GRADED_SPINE_INV) THEN
    REWRITE_TAC[GSYM(ASSUME `source_readAt d leaf=mkAppN(EBVar(d-1-slot))(MAP(source_readAt d)(getAppArgs leaf))`)] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[interp;GSYM MAP_o;o_DEF] THEN
     REWRITE_TAC[GSYM(ASSUME `values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf)`)] THEN
     MESON_TAC[]];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
     `leaf:kexpr`;`slot:num`;`ty:kexpr`;`candidate:num->V`]SOURCE_HOLE_LEAF_APPLICATION) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MP_TAC(ASSUME `st_IsTy S(interp S cval env(source_readAt d leaf)phi candidate)`) THEN
    REWRITE_TAC[ASSUME `interp S cval env(source_readAt d leaf)phi candidate=
     spine_apps S(candidate(d-1-slot))(MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf))`;
     GSYM(ASSUME `values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf)`)] THEN
    MESON_TAC[ST_ISTY_NE_PT]]);;
let SOURCE_GRADED_HOLE_TELESCOPE_FIT = prove
 (`!S cval env phi d leaf slot ty candidate values frozenVal frozenEnv levels params fs terminal.
   SetTheory S /\ getAppFn leaf=EFVar slot ty /\
   source_gradedTy S cval env phi candidate(source_readAt d leaf) /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) /\
   LENGTH values=LENGTH fs /\
   st_mem S(candidate(d-1-slot))(source_piFields S frozenVal frozenEnv levels params fs terminal) ==>
   source_spineFit S frozenVal frozenEnv levels params fs values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `leaf:kexpr`;`slot:num`;`ty:kexpr`;`candidate:num->V`;`values:V list`]SOURCE_GRADED_HOLE_SPINE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_SLOTS_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[`(candidate:num->V)(d-1-slot)`;`terminal:(num->V)->V`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_GRADED_HOLE_FAMILY_FIT = prove
 (`!S cval env phi d leaf slot ty candidate values frozenVal frozenEnv levels params fs g.
   SetTheory S /\ getAppFn leaf=EFVar slot ty /\
   source_gradedTy S cval env phi candidate(source_readAt d leaf) /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) /\
   LENGTH values=LENGTH fs /\
   candidate(d-1-slot)=source_holeFamily S frozenVal frozenEnv levels params fs g ==>
   source_spineFit S frozenVal frozenEnv levels params fs values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `leaf:kexpr`;`slot:num`;`ty:kexpr`;`candidate:num->V`;`values:V list`]SOURCE_GRADED_HOLE_SPINE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `candidate(d-1-slot)=source_holeFamily S frozenVal frozenEnv levels params fs g`] THEN STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_HOLE_SLOTS_FIT THEN EXISTS_TAC `g:V list->V` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_graded_hole_index_fit_theorems=[
 "SOURCE_GRADED_HOLE_SPINE",SOURCE_GRADED_HOLE_SPINE;
 "SOURCE_GRADED_HOLE_TELESCOPE_FIT",SOURCE_GRADED_HOLE_TELESCOPE_FIT;
 "SOURCE_GRADED_HOLE_FAMILY_FIT",SOURCE_GRADED_HOLE_FAMILY_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRADED HOLE INDEX FIT VERIFIED] %s\n%!" name)source_graded_hole_index_fit_theorems;;
