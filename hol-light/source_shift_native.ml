(* Source native dispatch is restricted to its exact one- and two-argument
   constant shapes. All other syntax is an unchanged negative result. *)
open Con_leche;;
open Source_native;;
open Source_stuck_sound;;
open Source_shift_native_calls;;
let SOURCE_NATIVE_SHAPE = new_definition
 `source_nativeShape e <=> (?c a. e=EApp(EConst c [])a) \/ (?c a b. e=EApp(EApp(EConst c [])a)b)`;;
let SOURCE_NATIVE_NO_SHAPE = prove
 (`!e r env d. ~source_nativeShape e ==> source_reduceNat r env d e=INR NONE`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REDUCE_NAT;SOURCE_NATIVE_SHAPE;distinctness "kexpr";injectivity "kexpr"] THEN
  REPEAT(source_stuck_match_case_tac THEN REWRITE_TAC[distinctness "kexpr";injectivity "kexpr"]) THEN
  MESON_TAC[]);;
let SOURCE_DEPTH_NATIVE_SHAPE = prove
 (`!e p. source_nativeShape(source_depthShift p e) <=> source_nativeShape e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NATIVE_SHAPE] THEN EQ_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC))
   (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `b:kexpr` ASSUME_TAC)))) THENL
   [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC[`c:kname`;`source_depthUnshift p a`] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `source_depthUnshift p`) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT_INVERSE;SOURCE_DEPTH_UNSHIFT];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`c:kname`;`source_depthUnshift p a`;`source_depthUnshift p b`] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `source_depthUnshift p`) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT_INVERSE;SOURCE_DEPTH_UNSHIFT];
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC[`c:kname`;`source_depthShift p a`] THEN ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`c:kname`;`source_depthShift p a`;`source_depthShift p b`] THEN ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT]]);;
let SOURCE_DEPTH_REDUCE_NAT = prove
 (`!env r p d e. source_callsShift env r /\ p<=d /\ source_frame d e ==>
   source_reduceNat r env(SUC d)(source_depthShift p e)=
   source_depthMap(source_optionMap(source_depthShift p))(source_reduceNat r env d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_nativeShape e` THENL
   [MP_TAC(REWRITE_RULE[SOURCE_NATIVE_SHAPE](ASSUME `source_nativeShape e`)) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr` SUBST_ALL_TAC))
     (X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `b:kexpr` SUBST_ALL_TAC)))) THENL
     [MATCH_MP_TAC SOURCE_DEPTH_NATIVE_CONST;MATCH_MP_TAC SOURCE_DEPTH_NATIVE_BINARY_APP] THEN
    ASM_MESON_TAC[SOURCE_FRAME_APP];
    ASM_SIMP_TAC[SOURCE_NATIVE_NO_SHAPE;SOURCE_DEPTH_NATIVE_SHAPE;SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP]]);;
let source_shift_native_theorems = [
 "SOURCE_NATIVE_NO_SHAPE",SOURCE_NATIVE_NO_SHAPE;
 "SOURCE_DEPTH_NATIVE_SHAPE",SOURCE_DEPTH_NATIVE_SHAPE;
 "SOURCE_DEPTH_REDUCE_NAT",SOURCE_DEPTH_REDUCE_NAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT NATIVE VERIFIED] %s\n%!" name)source_shift_native_theorems;;
