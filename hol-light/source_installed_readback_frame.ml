(* The actual group restoration frame is the installed carrier frame.
   Common parameter fits are derived from the typed named application. *)
open Con_leche;;
open Source_readback_frame_group;;
open Source_named_group_readback;;
open Source_nat_reduction;;
let SOURCE_RESTORED_KEY_ARGUMENTS = new_definition
 `source_restoredKeyArguments ctx prog dt ds=
   MAP(source_readAt dt)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)`;;
let SOURCE_RESTORED_KEY_FRAME = new_definition
 `source_restoredKeyFrame S cval env phi ctx prog dt target ds=
   source_consValues(MAP(\a. interp S cval env a phi target)(source_restoredKeyArguments ctx prog dt ds))
    (\i. st_empty S)`;;
let SOURCE_INSTALLED_READBACK_GROUP_FRAME = prove
 (`!S D env cval phi target ctx prog dt grp us ds hi m n rest.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND(source_restoredKeyArguments ctx prog dt ds)rest))phi target /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND(source_restoredKeyArguments ctx prog dt ds)rest))phi target=st_pt S) /\
   hi=source_hiAt ctx(LENGTH prog) /\ ALL(\e. source_fvarRange e<=hi)ds ==>
   source_readbackFrame S cval env phi
    (source_nestHoleImg ctx(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog))
    (hi+LENGTH grp)dt target=
   source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
     (source_restoredKeyFrame S cval env phi ctx prog dt target ds)
     (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)
      (source_restoredKeyFrame S cval env phi ctx prog dt target ds))grp)
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `target:num->V`;`us:klevel list`;`source_restoredKeyArguments ctx prog dt ds`;`rest:kexpr list`;
    `grp:(kname#kexpr)list`;`m:num`;`n:kname`]SOURCE_NAMED_GROUP_READBACK_VALUES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RESTORED_KEY_ARGUMENTS;LENGTH_MAP] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_RESTORED_KEY_ARGUMENTS];ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`dt:num`;`target:num->V`;`grp:(kname#kexpr)list`;`us:klevel list`;
    `ds:kexpr list`;`hi:num`]SOURCE_NEST_READBACK_FRAME_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;GSYM SOURCE_RESTORED_KEY_ARGUMENTS;
    SOURCE_RESTORED_KEY_FRAME] THEN ASM_REWRITE_TAC[]);;
let source_installed_readback_frame_theorems=["SOURCE_INSTALLED_READBACK_GROUP_FRAME",SOURCE_INSTALLED_READBACK_GROUP_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTALLED READBACK FRAME VERIFIED] %s\n%!" name)source_installed_readback_frame_theorems;;
