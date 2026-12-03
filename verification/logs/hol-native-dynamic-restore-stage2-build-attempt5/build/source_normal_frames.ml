(* Successful native results and stored delta values provide the frames
   needed by recursive weak-head normalization. These are syntax facts. *)
open Con_leche;;
open Source_native_execution;;
open Source_delta;;
open Source_value_scope;;
open Source_projection_run;;
let SOURCE_NATIVE_OUTPUT_CLOSED = prove
 (`!r env d e out. source_reduceNat r env d e=INR(SOME out) ==>
   source_fvarRange out=0 /\ source_bvarBound out=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`r:source_calls`;`env:kenv`;`d:num`;`out:kexpr`]SOURCE_NATIVE_DISPATCH_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr` SUBST_ALL_TAC))
   (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `b:kexpr` SUBST_ALL_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_NATIVE_UNARY_SUCCESS;SOURCE_FVARRANGE;SOURCE_BVARBOUND];
    ASM_MESON_TAC[SOURCE_NATIVE_BINARY_SUCCESS;SOURCE_NATIVE_RESULT_CLOSED]]);;
let SOURCE_NATIVE_OUTPUT_FRAME = prove
 (`!r env d e out. source_reduceNat r env d e=INR(SOME out) ==> source_frame d out`,
  MESON_TAC[SOURCE_NATIVE_OUTPUT_CLOSED;SOURCE_CLOSED_FRAME]);;
let SOURCE_DELTA_OUTPUT_FRAME = prove
 (`!env d e out. source_envScoped env /\ source_frame d e /\ source_unfoldDefinition env e=SOME out ==>
   source_frame d out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`e:kexpr`;`out:kexpr`]SOURCE_UNFOLD_DEFINITION_SPEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `value:kexpr`(X_CHOOSE_THEN `hint:reducibility_hint` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[SOURCE_FRAME_MKAPPN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
    ASM_MESON_TAC[SOURCE_SCOPE_DEFINITION;SOURCE_CLOSED_WITH_PARAMS];
    ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP]]);;
let source_normal_frames_theorems = [
 "SOURCE_NATIVE_OUTPUT_CLOSED",SOURCE_NATIVE_OUTPUT_CLOSED;
 "SOURCE_NATIVE_OUTPUT_FRAME",SOURCE_NATIVE_OUTPUT_FRAME;
 "SOURCE_DELTA_OUTPUT_FRAME",SOURCE_DELTA_OUTPUT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL FRAMES VERIFIED] %s\n%!" name)source_normal_frames_theorems;;
