(* A member coordinate of a restored group is its actual named former
   applied to the key, read in the inherited restoration frame. *)
open Con_leche;;
open Source_fitted_readback_frame;;
open Source_readback_frame_group;;
open Source_readback_slot;;
open Source_prefix_values;;
open Source_restored_range;;
open Source_partial_reading;;
open Source_nest_readback;;
open Source_hole_restored_arity;;
open Source_generated_closure;;
let SOURCE_NEST_READBACK_NAMED_BOUNDS = prove
 (`!S cval env phi ctx prog dt target us ds hi n.
   source_nestStackClosed prog /\ ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=hi)ds ==>
   interp S cval env(source_readAt dt(mkAppN(EConst n us)
    (MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)))phi target=
   interp S cval env(source_readAt hi(mkAppN(EConst n us)ds))phi
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mkAppN(EConst n us)ds`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`source_nestHoleImg ctx prog`;`hi:num`;`dt:num`;
   `source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target`;`target:num->V`]
    SOURCE_PARTIAL_REPLACEMENT_READ_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_APPS_RANGE THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_0] THEN ASM_MESON_TAC[ALL_MEM];
      MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED THEN REWRITE_TAC[SOURCE_BVARBOUND] THEN ASM_MESON_TAC[ALL_MEM];
      MATCH_MP_TAC SOURCE_NEST_READBACK_IMAGES THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS]]);;
let SOURCE_NEST_GROUP_READBACK_SLOT = prove
 (`!S cval env phi ctx prog dt target us ds grp hi j p.
   hi=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\ ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=hi)ds /\
   source_nthOption grp j=SOME p ==>
   source_readbackFrame S cval env phi
    (source_nestHoleImg ctx(APPEND(REVERSE(MAP(\q:kname#kexpr.
      SourceNestHole(SourceNestKey(FST q)us ds)hi)grp))prog))
    (hi+LENGTH grp)dt target((hi+LENGTH grp)-1-(hi+j))=
   interp S cval env(source_readAt hi(mkAppN(EConst(FST p)us)ds))phi
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(grp:(kname#kexpr)list) /\ EL j grp=p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`dt:num`;`target:num->V`;
   `grp:(kname#kexpr)list`;`us:klevel list`;`ds:kexpr list`;`hi:num`]SOURCE_NEST_READBACK_FRAME_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NEST_READBACK_NAMED_BOUNDS] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(hi+LENGTH(grp:(kname#kexpr)list))-1-(hi+j)=LENGTH grp-1-j` (SUBST1_TAC o REWRITE_RULE[ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]) THENL
   [MP_TAC(SPECL[`hi:num`;`0`;`LENGTH(grp:(kname#kexpr)list)`;`j:num`]SOURCE_OWNER_SLOT_OFFSET) THEN
    REWRITE_TAC[LE_0;ADD_CLAUSES;SUB_0];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP(\q:kname#kexpr. interp S cval env(source_readAt hi(mkAppN(EConst(FST q)us)ds))phi
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target))grp`;
   `source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target`;`j:num`]
    SOURCE_CONS_VALUES_INDEX) THEN ASM_SIMP_TAC[LENGTH_MAP;EL_MAP]);;
let source_group_readback_slot_theorems=[
 "SOURCE_NEST_READBACK_NAMED_BOUNDS",SOURCE_NEST_READBACK_NAMED_BOUNDS;
 "SOURCE_NEST_GROUP_READBACK_SLOT",SOURCE_NEST_GROUP_READBACK_SLOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP READBACK SLOT VERIFIED] %s\n%!" name)source_group_readback_slot_theorems;;
