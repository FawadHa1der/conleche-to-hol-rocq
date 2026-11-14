(* Growing and resetting the actual nested stack preserves the restoration
   bound. Closing then restoring the recorded telescope leaves only parameters. *)
open Con_leche;;
open Source_restored_range;;
open Source_normal_walk_stack;;
let SOURCE_NEST_STACK_RANGE_PREPEND = prove
 (`!hs ctx prog. source_nestStackRange ctx prog /\
   ALL(\h. ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))(source_keyArgs(source_holeKey h)))hs ==>
   source_nestStackRange ctx(APPEND hs prog)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ALL;SOURCE_NEST_STACK_RANGE] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[];
    UNDISCH_TAC `ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(source_keyArgs(source_holeKey h))` THEN
    MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;GSYM ADD_ASSOC;LE_ADD_LCANCEL;LE_ADDR]]);;
let SOURCE_NEST_FRAME_STACK_RANGE = prove
 (`!ctx prog ds (grp:(kname#kexpr)list) us hi. source_nestStackRange ctx prog /\
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))ds ==>
   source_nestStackRange ctx(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NEST_STACK_RANGE_PREPEND THEN
  ASM_REWRITE_TAC[SOURCE_ALL_REVERSE;ALL_MAP;o_DEF;SOURCE_HOLEKEY;SOURCE_KEYARGS;ALL_T]);;
let SOURCE_NEST_WALK_STACK_RANGE = prove
 (`!ctx prog ds. source_nestStackRange ctx prog ==> source_nestStackRange ctx(source_nestWalkStack ctx prog ds)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_NEST_STACK_RANGE]);;
let SOURCE_NEST_CTOR_NF_RANGE = prove
 (`!ctx prog hi us ds cv fs body. hi=source_hiAt ctx(LENGTH prog) /\ source_nestStackRange ctx prog /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_rawFieldFrames hi fs /\ source_frame(hi+LENGTH fs)body ==>
   source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi us ds cv fs body))<=source_ctxNumParams ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE] THEN
  MATCH_MP_TAC SOURCE_REPLACE_RESTORE_RANGE THEN EXISTS_TAC `hi:num` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSE_TELESCOPE_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_HOLE_RESTORE_RANGE THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NEST_FIELDS_NF_RANGE = prove
 (`!ctx r env fuel prog hi n crest st ks fs body st' us ds cv.
   source_whnfFrames r env /\ source_frame hi crest /\ hi=source_hiAt ctx(LENGTH prog) /\
   source_nestStackRange ctx prog /\ ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi n 0 crest st=INR(ks,(fs,(body,st'))) ==>
   source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi us ds cv fs body))<=source_ctxNumParams ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
    `hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;
    `body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_NEST_CTOR_NF_RANGE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_nested_range_theorems=[
 "SOURCE_NEST_STACK_RANGE_PREPEND",SOURCE_NEST_STACK_RANGE_PREPEND;
 "SOURCE_NEST_FRAME_STACK_RANGE",SOURCE_NEST_FRAME_STACK_RANGE;
 "SOURCE_NEST_WALK_STACK_RANGE",SOURCE_NEST_WALK_STACK_RANGE;
 "SOURCE_NEST_CTOR_NF_RANGE",SOURCE_NEST_CTOR_NF_RANGE;
 "SOURCE_NEST_FIELDS_NF_RANGE",SOURCE_NEST_FIELDS_NF_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NESTED RANGE VERIFIED] %s\n%!" name)source_nested_range_theorems;;
