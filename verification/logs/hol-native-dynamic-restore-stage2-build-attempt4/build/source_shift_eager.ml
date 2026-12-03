(* The eager-argument dispatch flag is structural: shifting changes neither
   the reserved head nor the exact two-argument application shape. *)
open Con_leche;;
open Source_inference;;
open Source_shift_calls;;
let SOURCE_EAGER_SHAPE = prove
 (`!e. source_isEagerReduce e <=> ?us ty a. e=EApp(EApp(EConst source_eagerReduceName us)ty)a`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_IS_EAGER;distinctness "kexpr";injectivity "kexpr"] THEN
  STRUCT_CASES_TAC(ISPEC `a0:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "kexpr";injectivity "kexpr"] THEN
  STRUCT_CASES_TAC(ISPEC `a0':kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_DEPTH_IS_EAGER = prove
 (`!p e. source_isEagerReduce(source_depthShift p e) <=> source_isEagerReduce e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_EAGER_SHAPE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC[`us:klevel list`;`source_depthUnshift p ty`;`source_depthUnshift p a`] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `source_depthUnshift p`) THEN
    REWRITE_TAC[SOURCE_DEPTH_SHIFT_INVERSE;SOURCE_DEPTH_UNSHIFT];
    DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC[`us:klevel list`;`source_depthShift p ty`;`source_depthShift p a`] THEN
    ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT]]);;
let SOURCE_DEPTH_DEFEQ_ARG = prove
 (`!env r p d a ta ty. source_callsShift env r /\ p<=d /\ source_frame d ta /\ source_frame d ty ==>
   source_defeqArg r env(SUC d)(source_depthShift p a)(source_depthShift p ta)(source_depthShift p ty)=
    source_defeqArg r env d a ta ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_ARG;SOURCE_DEPTH_IS_EAGER] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT]);;
let source_shift_eager_theorems = [
 "SOURCE_EAGER_SHAPE",SOURCE_EAGER_SHAPE;
 "SOURCE_DEPTH_IS_EAGER",SOURCE_DEPTH_IS_EAGER;
 "SOURCE_DEPTH_DEFEQ_ARG",SOURCE_DEPTH_DEFEQ_ARG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT EAGER VERIFIED] %s\n%!" name)source_shift_eager_theorems;;
