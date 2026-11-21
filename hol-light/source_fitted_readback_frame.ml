(* The computed source restoration is the installed true extension once
   the actual checked prefix fits, including an empty container carrier. *)
open Con_leche;;
open Source_fitted_group_reading;;
open Source_readback_frame_group;;
open Source_nest_readback;;
open Source_partial_reading;;
open Source_hole_restored_arity;;
open Source_nat_reduction;;
let SOURCE_NEST_READBACK_NAMED_GROUP = prove
 (`!S cval env phi ctx prog hi dt target us ds grp.
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(source_frame hi)ds ==>
   MAP(\p:kname#kexpr. interp S cval env(source_readAt dt
    (mkAppN(EConst(FST p)us)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)))phi target)grp=
   MAP(\p:kname#kexpr. interp S cval env(source_readAt hi(mkAppN(EConst(FST p)us)ds))phi
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target))grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame hi(mkAppN(EConst(FST(p:kname#kexpr))us)ds)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FRAME_MKAPPN;SOURCE_FRAME_CONSTANT];ALL_TAC] THEN
  MP_TAC(SPECL[`mkAppN(EConst(FST(p:kname#kexpr))us)ds`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`source_nestHoleImg ctx prog`;`hi:num`;`dt:num`;
   `source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target`;`target:num->V`]
    SOURCE_PARTIAL_REPLACEMENT_READ_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME];
     MATCH_MP_TAC SOURCE_NEST_READBACK_IMAGES THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS]]);;
let SOURCE_LFP_FITTED_READBACK_FRAME = prove
 (`!S D env cval phi ctx prog hi dt target us ds grp.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\ ALL(source_frame hi)ds /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt hi a)phi
     (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target))ds) ==>
   source_readbackFrame S cval env phi
    (source_nestHoleImg ctx(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog))
    (hi+LENGTH grp)dt target=
   source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
    (source_groupKeyFrame S cval env phi hi ds(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)))grp)
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`dt:num`;`target:num->V`;`grp:(kname#kexpr)list`;`us:klevel list`;`ds:kexpr list`;`hi:num`]
    SOURCE_NEST_READBACK_FRAME_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;ALL_MEM];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NEST_READBACK_NAMED_GROUP] THEN DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_FITTED_GROUP_READING THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]) THEN
  ASM_REWRITE_TAC[]);;
let source_fitted_readback_frame_theorems=[
 "SOURCE_NEST_READBACK_NAMED_GROUP",SOURCE_NEST_READBACK_NAMED_GROUP;
 "SOURCE_LFP_FITTED_READBACK_FRAME",SOURCE_LFP_FITTED_READBACK_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED READBACK FRAME VERIFIED] %s\n%!" name)source_fitted_readback_frame_theorems;;
