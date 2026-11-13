(* Recover the exact semantic field and result lists from the constructor
   telescope returned by the source positivity pass. *)
open Con_leche;;
open Source_nonrecursive_record;;
let SOURCE_CLOSE_APP_ARGS = prove
 (`!e d k. getAppArgs(source_closeN d k e)=MAP(source_closeN d k)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;getAppArgs;MAP;MAP_APPEND] THEN MESON_TAC[]);;
let SOURCE_READ_APP_ARGS = prove
 (`!d e. getAppArgs(source_readAt d e)=MAP(source_readAt d)(getAppArgs e)`,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `source_readAt d=source_closeN d 0` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_READ_AT];REWRITE_TAC[SOURCE_CLOSE_APP_ARGS]]);;
let SOURCE_READ_CTOR_PARTS = new_definition
 `source_readCtorParts d n e=match source_stripPis n(source_readAt d e) with
   SOME parts -> parts | NONE -> ([],EBVar 0)`;;
let SOURCE_READ_CTOR_FIELDS = new_definition
 `source_readCtorFields d n e=FST(source_readCtorParts d n e)`;;
let SOURCE_READ_CTOR_RESULTS = new_definition
 `source_readCtorResults d n e=getAppArgs(SND(source_readCtorParts d n e))`;;
let SOURCE_READ_CTOR_EXACT = prove
 (`!d n e fs body. LENGTH fs=n /\ source_readAt d e=source_mkPis fs body ==>
   source_readCtorFields d n e=fs /\ source_readCtorResults d n e=getAppArgs body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_stripPis n(source_readAt d e)=SOME(fs,body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_MK_PIS];
    ASM_REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_RESULTS;SOURCE_READ_CTOR_PARTS;FST;SND]]);;
let SOURCE_READ_CTOR_NO_HOLES = prove
 (`!d n e nds body p. LENGTH nds=n /\
   source_readAt d e=source_mkPis(source_readFields d nds)(source_readAt(d+n)body) /\
   source_teleNoHoles p(source_readFields d nds) /\
   ALL(source_noHoles(source_afterHoles p(source_readFields d nds)))(MAP(source_readAt(d+n))(getAppArgs body)) ==>
   source_teleNoHoles p(source_readCtorFields d n e) /\
   ALL(source_noHoles(source_afterHoles p(source_readCtorFields d n e)))(source_readCtorResults d n e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d nds`;`source_readAt(d+n)body`]SOURCE_READ_CTOR_EXACT) THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;SOURCE_READ_APP_ARGS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let source_constructor_reading_parts_theorems=[
 "SOURCE_CLOSE_APP_ARGS",SOURCE_CLOSE_APP_ARGS;
 "SOURCE_READ_APP_ARGS",SOURCE_READ_APP_ARGS;
 "SOURCE_READ_CTOR_EXACT",SOURCE_READ_CTOR_EXACT;
 "SOURCE_READ_CTOR_NO_HOLES",SOURCE_READ_CTOR_NO_HOLES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR READING PARTS VERIFIED] %s\n%!" name)source_constructor_reading_parts_theorems;;
