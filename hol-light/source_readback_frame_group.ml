(* A whole mutual-group frame restores in source order. Its named values
   use the inherited key readback, independently of the newly added holes. *)
open Con_leche;;
open Source_readback_frame_stack;;
open Source_nested_image_closure;;
let SOURCE_HOLE_READBACK_VALUE = new_definition
 `source_holeReadbackValue S cval env phi ctx prog dt target h=
   interp S cval env(source_readAt dt
    (mkAppN(EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)))
     (MAP(source_replaceFVars(source_nestHoleImg ctx prog))(source_keyArgs(source_holeKey h)))))phi target`;;
let SOURCE_NEST_READBACK_FRAME_PREFIX = prove
 (`!prefix S cval env phi ctx prog dt target.
   ALL(\h. ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))(source_keyArgs(source_holeKey h)))prefix ==>
   source_readbackFrame S cval env phi(source_nestHoleImg ctx(APPEND prefix prog))
    (source_hiAt ctx(LENGTH(APPEND prefix prog)))dt target=
   source_consValues(REVERSE(MAP(source_holeReadbackValue S cval env phi ctx prog dt target)prefix))
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt target)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[APPEND;MAP;REVERSE;SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(source_replaceFVars(source_nestHoleImg ctx(APPEND(t:source_nest_hole list)prog)))(source_keyArgs(source_holeKey h))=
    MAP(source_replaceFVars(source_nestHoleImg ctx prog))(source_keyArgs(source_holeKey h))` ASSUME_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_NEST_HOLE_REPLACE_APPEND THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  ASM_SIMP_TAC[APPEND;SOURCE_NEST_READBACK_FRAME_CONS;MAP;REVERSE;
    SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES;SOURCE_HOLE_READBACK_VALUE]);;
let SOURCE_NEST_READBACK_FRAME_GROUP = prove
 (`!S cval env phi ctx prog dt target grp us ds hi.
   hi=source_hiAt ctx(LENGTH prog) /\ ALL(\e. source_fvarRange e<=hi)ds ==>
   source_readbackFrame S cval env phi
    (source_nestHoleImg ctx(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog))
    (hi+LENGTH grp)dt target=
   source_consValues(MAP(\p:kname#kexpr. interp S cval env(source_readAt dt
     (mkAppN(EConst(FST p)us)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)))phi target)grp)
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp)`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`dt:num`;`target:num->V`]SOURCE_NEST_READBACK_FRAME_PREFIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_ALL_REVERSE;ALL_MAP;o_DEF;SOURCE_HOLEKEY;SOURCE_KEYARGS;ALL_T] THEN
    UNDISCH_TAC `ALL(\e. source_fvarRange e<=hi)ds` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[ALL_T];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(APPEND(REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog))=
    hi+LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;LENGTH_REVERSE;LENGTH_MAP] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN MESON_TAC[ADD_SYM];ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP_REVERSE;REVERSE_REVERSE;GSYM MAP_o;o_DEF;SOURCE_HOLE_READBACK_VALUE;
    SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS]);;
let source_readback_frame_group_theorems=[
 "SOURCE_NEST_READBACK_FRAME_PREFIX",SOURCE_NEST_READBACK_FRAME_PREFIX;
 "SOURCE_NEST_READBACK_FRAME_GROUP",SOURCE_NEST_READBACK_FRAME_GROUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READBACK FRAME GROUP VERIFIED] %s\n%!" name)source_readback_frame_group_theorems;;
