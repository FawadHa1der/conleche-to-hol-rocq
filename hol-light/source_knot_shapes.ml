(* Operational invariants required by hereditary proof irrelevance. The actual
   knot preserves sort and Pi shapes at weak head, at every recursion budget. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_native;;
open Source_delta;;
open Source_whnf_core;;
open Source_whnf_loop;;
open Source_prop_execution;;
open Source_knot;;
let SOURCE_LOOP_VALUE_SHAPE = prove
 (`!fuel r env d e out.
    (!w. source_call_whnfcore r F env d e = INR w ==> w=e) /\
    source_reduceNat r env d e = INR NONE /\ source_unfoldDefinition env e = NONE /\
    source_whnfLoop r env d fuel e = INR out ==> out=e`,
  GEN_TAC THEN MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_WHNF_LOOP; SOURCE_WHNF_STEP; SOURCE_FAIL; distinctness "sum"; SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN SUBGOAL_THEN `x:kexpr=e` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x':kexpr option=NONE` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "sum"]; ALL_TAC] THEN
  FIRST_X_ASSUM MP_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_KNOT_CORE_SORT_SHAPE = prove
 (`!fuel mode cheap env d u out. source_call_whnfcore (source_pureKnot mode fuel) cheap env d (ESort u) = INR out ==> out=ESort u`,
  GEN_TAC THEN MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNFCORE; SOURCE_WHNF_CORE_BODY; SOURCE_FAIL;
    distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_KNOT_CORE_PI_SHAPE = prove
 (`!fuel mode cheap env d A B out. source_call_whnfcore (source_pureKnot mode fuel) cheap env d (EForall A B) = INR out ==> out=EForall A B`,
  GEN_TAC THEN MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNFCORE; SOURCE_WHNF_CORE_BODY; SOURCE_FAIL;
    distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_KNOT_WHNF_SORT_SHAPE = prove
 (`!fuel mode env d u out. source_call_whnf (source_pureKnot mode fuel) env d (ESort u) = INR out ==> out=ESort u`,
  GEN_TAC THEN MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNF; SOURCE_FAIL; distinctness "sum"];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOT_WHNF_SLOT; SOURCE_WHNF_BODY] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_LOOP_VALUE_SHAPE THEN MAP_EVERY EXISTS_TAC [`source_whnfLoopFuel`; `source_pureKnot mode n`; `env:kenv`; `d:num`] THEN
    ASM_REWRITE_TAC[SOURCE_REDUCE_NAT; SOURCE_UNFOLD_DEFINITION; SOURCE_UNFOLD_HEAD; getAppFn] THEN
    MESON_TAC[SOURCE_KNOT_CORE_SORT_SHAPE]]);;
let SOURCE_KNOT_WHNF_PI_SHAPE = prove
 (`!fuel mode env d A B out. source_call_whnf (source_pureKnot mode fuel) env d (EForall A B) = INR out ==> out=EForall A B`,
  GEN_TAC THEN MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNF; SOURCE_FAIL; distinctness "sum"];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOT_WHNF_SLOT; SOURCE_WHNF_BODY] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_LOOP_VALUE_SHAPE THEN MAP_EVERY EXISTS_TAC [`source_whnfLoopFuel`; `source_pureKnot mode n`; `env:kenv`; `d:num`] THEN
    ASM_REWRITE_TAC[SOURCE_REDUCE_NAT; SOURCE_UNFOLD_DEFINITION; SOURCE_UNFOLD_HEAD; getAppFn] THEN
    MESON_TAC[SOURCE_KNOT_CORE_PI_SHAPE]]);;
let SOURCE_KNOT_HEREDITARY_RECURSION = prove
 (`!mode env. source_hereditaryRecursion (source_pureKnot mode) env`,
  REWRITE_TAC[SOURCE_HEREDITARY_RECURSION; SOURCE_KNOT_IO_SLOT] THEN REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_INFERIO; SOURCE_FAIL; distinctness "sum"];
    MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE]; MESON_TAC[SOURCE_KNOT_WHNF_SORT_SHAPE]]);;
let source_knot_shapes_theorems = [
 "SOURCE_LOOP_VALUE_SHAPE",SOURCE_LOOP_VALUE_SHAPE;
 "SOURCE_KNOT_CORE_SORT_SHAPE",SOURCE_KNOT_CORE_SORT_SHAPE;
 "SOURCE_KNOT_CORE_PI_SHAPE",SOURCE_KNOT_CORE_PI_SHAPE;
 "SOURCE_KNOT_WHNF_SORT_SHAPE",SOURCE_KNOT_WHNF_SORT_SHAPE;
 "SOURCE_KNOT_WHNF_PI_SHAPE",SOURCE_KNOT_WHNF_PI_SHAPE;
 "SOURCE_KNOT_HEREDITARY_RECURSION",SOURCE_KNOT_HEREDITARY_RECURSION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE KNOT SHAPES VERIFIED] %s\n%!" name) source_knot_shapes_theorems;;
