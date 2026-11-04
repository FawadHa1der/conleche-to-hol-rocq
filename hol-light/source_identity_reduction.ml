(* Actual source beta reduction for recognized identity lambda telescopes. *)
open Con_leche;;
open Source_claims;;
open Source_syntax;;
open Source_reduction;;
open Source_delta;;
open Source_identity_syntax;;
let SOURCE_LAMS_CLOSED_RED = prove
 (`!args e body S cval env phi d. SetTheory S /\ source_isLams (LENGTH args) e body /\ source_bvarBound body=0 ==>
    source_redClaim S cval env phi d (mkAppN e args) body`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; SOURCE_IS_LAMS; mkAppN] THEN MESON_TAC[SOURCE_RED_REFL];
    POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; SOURCE_IS_LAMS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[mkAppN] THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN
    EXISTS_TAC `mkAppN (source_inst1 h 0 b) t` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_APPSPINE THEN MATCH_MP_TAC SOURCE_RED_BETA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ih THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`LENGTH (t:kexpr list)`;`b:kexpr`;`body:kexpr`;`h:kexpr`;`0`] SOURCE_LAMS_INSTANTIATE) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `source_inst1 h (LENGTH (t:kexpr list)) body=body` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC SOURCE_INST1_ABOVE_BOUND THEN ASM_REWRITE_TAC[LE_0])]);;
let SOURCE_SUB_ASSOC = prove
 (`!p m n. (m-n)-p=m-(n+p)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SUB; ADD_CLAUSES]);;
let SOURCE_SUB_LE_SELF = prove
 (`!n m. m-n<=m`,
  SUBGOAL_THEN `!x. PRE x<=x` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[PRE; LE; LE_REFL]; ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[SUB; LE_REFL] THEN ASM_MESON_TAC[LE_TRANS]);;
let SOURCE_SUB_LAST_INDEX = prove
 (`!n j. j<n ==> n-j=SUC (n-1-j)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN GEN_TAC THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SUB_0; SUC_SUB1; SUB_SUC; LT_SUC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[SOURCE_SUB_ASSOC; ONE; ADD_CLAUSES]);;
let SOURCE_LAST_INDEX_BOUND = prove
 (`!n j. j<n ==> n-1-j<n`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THENL [REWRITE_TAC[LT]; REWRITE_TAC[SUC_SUB1] THEN DISCH_TAC THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `m:num` THEN REWRITE_TAC[SOURCE_SUB_LE_SELF; LT]]);;
let SOURCE_LAMS_PROJECTED_RED = prove
 (`!args j e S cval env phi d. SetTheory S /\ source_isLams (LENGTH args) e (EBVar j) /\
    j<LENGTH args /\ ALL (\a. source_bvarBound a=0) args ==>
    source_redClaim S cval env phi d (mkAppN e args) (source_getD args (LENGTH args-1-j) e)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; SOURCE_IS_LAMS; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[mkAppN] THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN
  EXISTS_TAC `mkAppN (source_inst1 h 0 b) t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_APPSPINE THEN MATCH_MP_TAC SOURCE_RED_BETA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_isLams (LENGTH (t:kexpr list)) (source_inst1 h 0 b) (source_inst1 h (LENGTH (t:kexpr list)) (EBVar j))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`LENGTH (t:kexpr list)`;`b:kexpr`;`EBVar j`;`h:kexpr`;`0`] SOURCE_LAMS_INSTANTIATE) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `j=LENGTH (t:kexpr list)` THENL
   [ASM_REWRITE_TAC[SUC_SUB1; SUB_REFL; SOURCE_GET_D] THEN
    MATCH_MP_TAC SOURCE_LAMS_CLOSED_RED THEN ASM_MESON_TAC[SOURCE_INST1]; ALL_TAC] THEN
  SUBGOAL_THEN `j<LENGTH (t:kexpr list)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_SUC_LE; LE_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(LENGTH (t:kexpr list)<j)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_TRANS; LT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `source_isLams (LENGTH (t:kexpr list)) (source_inst1 h 0 b) (EBVar j)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_isLams (LENGTH (t:kexpr list)) (source_inst1 h 0 b) (source_inst1 h (LENGTH (t:kexpr list)) (EBVar j))` THEN
    ASM_REWRITE_TAC[SOURCE_INST1]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUC_SUB1; SOURCE_SUB_LAST_INDEX; SOURCE_GET_D; NOT_SUC; PRE] THEN
  SUBGOAL_THEN `source_getD t (LENGTH (t:kexpr list)-1-j) (ELam A b)=source_getD t (LENGTH (t:kexpr list)-1-j) (source_inst1 h 0 b)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_D_INDEPENDENT THEN MATCH_MP_TAC SOURCE_LAST_INDEX_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ih THEN
  ASM_REWRITE_TAC[]));;
let source_identity_reduction_theorems = [
 "SOURCE_LAMS_CLOSED_RED",SOURCE_LAMS_CLOSED_RED;
 "SOURCE_SUB_ASSOC",SOURCE_SUB_ASSOC;
 "SOURCE_SUB_LE_SELF",SOURCE_SUB_LE_SELF;
 "SOURCE_SUB_LAST_INDEX",SOURCE_SUB_LAST_INDEX;
 "SOURCE_LAST_INDEX_BOUND",SOURCE_LAST_INDEX_BOUND;
 "SOURCE_LAMS_PROJECTED_RED",SOURCE_LAMS_PROJECTED_RED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IDENTITY REDUCTION VERIFIED] %s\n%!" name) source_identity_reduction_theorems;;
