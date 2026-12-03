(* Actual checked major fabrication: exact annotation-scope gate, inferIO,
   type comparison and optional proof-irrelevance comparison are all retained. *)
open Con_leche;;
open Source_major;;
open Source_shift_proof_irrel;;
open Source_shift_guards;;
let SOURCE_CHECKED_FABRICATION_FRAME = prove
 (`!mode r env d tm major fab v. source_frame d major /\
   source_checkedFabrication mode r env d tm major fab=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN COND_CASES_TAC THENL
   [ALL_TAC;ASM_MESON_TAC[injectivity "sum"]] THEN
  SUBGOAL_THEN `source_frame d fab` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `tfab:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `ok:bool`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN SUBST_ALL_TAC(SPEC `ok:bool` BOOL_CASES_AX) THEN REWRITE_TAC[] THENL
   [ALL_TAC;ASM_MESON_TAC[injectivity "sum"]] THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `yes:bool`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN SUBST_ALL_TAC(SPEC `yes:bool` BOOL_CASES_AX) THEN ASM_MESON_TAC[injectivity "sum"]);;
let SOURCE_DEPTH_CHECKED_FABRICATION = prove
 (`!env r mode p d tm major fab. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame d tm /\ source_frame d major /\ source_frame d fab ==>
   source_checkedFabrication mode r env(SUC d)(source_depthShift p tm)(source_depthShift p major)(source_depthShift p fab)=
   source_depthMap(source_depthShift p)(source_checkedFabrication mode r env d tm major fab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN
  SUBGOAL_THEN `source_scopeAllowed(SUC d)(source_depthShift p fab)(source_depthShift p major)=source_scopeAllowed d fab major`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_DEPTH_SCOPE_ALLOWED;SOURCE_FRAME];ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tfab:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tfab` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p tm)(source_depthShift p tfab)=source_call_defeq r env d tm tfab`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN X_GEN_TAC `ok:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_PROOF_IRREL] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN X_GEN_TAC `yes:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP]);;
let source_shift_fabrication_theorems = [
 "SOURCE_CHECKED_FABRICATION_FRAME",SOURCE_CHECKED_FABRICATION_FRAME;
 "SOURCE_DEPTH_CHECKED_FABRICATION",SOURCE_DEPTH_CHECKED_FABRICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT FABRICATION VERIFIED] %s\n%!" name)source_shift_fabrication_theorems;;
