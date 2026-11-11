(* Exact application and literal branches of stuck comparison, plus the
   injective free-variable index change used by its direct variable case. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_unit;;
open Source_shift_lazy_loop;;
open Source_shift_spine;;
open Source_shift_literal;;
let SOURCE_SHIFT_INDEX = new_definition
 `source_shiftIndex p i=if p<=i then SUC i else i`;;
let SOURCE_DEPTH_INDEX_INJECTIVE = prove
 (`!p i j. source_shiftIndex p i=source_shiftIndex p j <=> i=j`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`p:num`;`EFVar i(ESort LZero)`;`EFVar j(ESort LZero)`]SOURCE_DEPTH_SHIFT_INJECTIVE) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_SHIFT_INDEX] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "kexpr"]));;
let SOURCE_STUCK_APPS = new_definition
 `source_stuckApps r env d a b=if LENGTH(getAppArgs a)=LENGTH(getAppArgs b) then
   source_bind(source_call_defeq r env d(getAppFn a)(getAppFn b))(\eh.
    if eh then source_bind(source_defEqList r env d(getAppArgs a)(getAppArgs b))
     (\es. if es then INR T else source_stuckIrrel r env d a b) else source_stuckIrrel r env d a b)
   else source_stuckIrrel r env d a b`;;
let SOURCE_STUCK_APPS_REFERENCE = prove
 (`!mode r env d f x g y. source_defeqStuck mode r env d(EApp f x)(EApp g y)=
   source_stuckApps r env d(EApp f x)(EApp g y)`,
  REWRITE_TAC[SOURCE_DEFEQ_STUCK;SOURCE_STUCK_APPS]);;
let SOURCE_DEPTH_STUCK_APPS = prove
 (`!env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_stuckApps r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_stuckApps r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(getAppFn a) /\ source_frame d(getAppFn b) /\
   ALL(source_frame d)(getAppArgs a) /\ ALL(source_frame d)(getAppArgs b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_STUCK_APPS;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_DEFEQ_CALL;SOURCE_DEPTH_DEFEQ_LIST;SOURCE_DEPTH_STUCK_IRREL]);;
let SOURCE_DEPTH_STRING_LEFT_CALL = prove
 (`!env r p d s b. source_callsShift env r /\ p<=d /\ source_frame d b ==>
   source_call_defeq r env(SUC d)(strLitToConstructor s)(source_depthShift p b)=
   source_call_defeq r env d(strLitToConstructor s)b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(strLitToConstructor s)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_STR_CTOR_CLOSED];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`p:num`;`d:num`;`strLitToConstructor s`;`b:kexpr`]SOURCE_DEPTH_DEFEQ_CALL) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_STR_CTOR]);;
let SOURCE_DEPTH_STRING_RIGHT_CALL = prove
 (`!env r p d s a. source_callsShift env r /\ p<=d /\ source_frame d a ==>
   source_call_defeq r env(SUC d)(source_depthShift p a)(strLitToConstructor s)=
   source_call_defeq r env d a(strLitToConstructor s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(strLitToConstructor s)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_STR_CTOR_CLOSED];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`p:num`;`d:num`;`a:kexpr`;`strLitToConstructor s`]SOURCE_DEPTH_DEFEQ_CALL) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_STR_CTOR]);;
let source_shift_stuck_parts_theorems = [
 "SOURCE_DEPTH_INDEX_INJECTIVE",SOURCE_DEPTH_INDEX_INJECTIVE;
 "SOURCE_STUCK_APPS_REFERENCE",SOURCE_STUCK_APPS_REFERENCE;
 "SOURCE_DEPTH_STUCK_APPS",SOURCE_DEPTH_STUCK_APPS;
 "SOURCE_DEPTH_STRING_LEFT_CALL",SOURCE_DEPTH_STRING_LEFT_CALL;
 "SOURCE_DEPTH_STRING_RIGHT_CALL",SOURCE_DEPTH_STRING_RIGHT_CALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT STUCK PARTS VERIFIED] %s\n%!" name)source_shift_stuck_parts_theorems;;
