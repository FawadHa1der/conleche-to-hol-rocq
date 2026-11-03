(* Annotated source-variable contexts and their closed, graded readings.
   The structural leaf discipline is separate from valuation-dependent grading. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Spine_model;;
open Graded_context;;
let SOURCE_GRADEDTY = new_definition
 `source_gradedTy S cval env phi rho e <=>
    GradedDenoted S cval env e phi rho /\ st_IsTy S (interp S cval env e phi rho)`;;
let SOURCE_CTXOKS = new_definition
 `source_ctxOkS S cval env phi d Gamma e <=> LENGTH Gamma = d /\
    (!i ty. MEM (i,ty) (source_fvarLeaves e) ==> i < d /\ source_wscoped i ty /\
      ?A. ctx_lookup Gamma (d-1-i) = SOME A /\
        !rho. GSat S cval env Gamma phi rho ==>
          interp S cval env (source_readAt d ty) phi rho =
          interp S cval env A phi (shiftE (SUC (d-1-i)) 0 rho))`;;
let SOURCE_LEAVESGR = new_definition
 `source_leavesGr S cval env phi d e rho <=>
    !i ty. MEM (i,ty) (source_fvarLeaves e) ==>
      source_gradedTy S cval env phi rho (source_readAt d ty)`;;
let SOURCE_CTXOK = new_definition
 `source_ctxOk S cval env phi d Gamma e <=> source_ctxOkS S cval env phi d Gamma e /\
    !rho. GSat S cval env Gamma phi rho ==> source_leavesGr S cval env phi d e rho`;;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_NIL_LEAVES\n%!";;
let SOURCE_CTX_NIL_LEAVES = prove
 (`!S cval env phi d Gamma e. LENGTH Gamma = d /\ source_fvarLeaves e = [] ==>
    source_ctxOk S cval env phi d Gamma e`,
  REWRITE_TAC[SOURCE_CTXOK; SOURCE_CTXOKS; SOURCE_LEAVESGR] THEN SIMP_TAC[MEM]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_SUB\n%!";;
let SOURCE_CTX_SUB = prove
 (`!S cval env phi d Gamma e e'. source_leavesSub e' e /\ source_ctxOkS S cval env phi d Gamma e ==>
    source_ctxOkS S cval env phi d Gamma e'`,
  REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_CTXOKS] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_LEAVES_GR_SUB\n%!";;
let SOURCE_LEAVES_GR_SUB = prove
 (`!S cval env phi d e e' rho. source_leavesSub e' e /\ source_leavesGr S cval env phi d e rho ==>
    source_leavesGr S cval env phi d e' rho`,
  REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_LEAVESGR] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_APP\n%!";;
let SOURCE_CTX_APP = prove
 (`!S cval env phi d Gamma f a. source_ctxOkS S cval env phi d Gamma (EApp f a) <=>
    source_ctxOkS S cval env phi d Gamma f /\ source_ctxOkS S cval env phi d Gamma a`,
  REWRITE_TAC[SOURCE_CTXOKS; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_LAM\n%!";;
let SOURCE_CTX_LAM = prove
 (`!S cval env phi d Gamma A b. source_ctxOkS S cval env phi d Gamma (ELam A b) <=>
    source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma b`,
  REWRITE_TAC[SOURCE_CTXOKS; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_PI\n%!";;
let SOURCE_CTX_PI = prove
 (`!S cval env phi d Gamma A b. source_ctxOkS S cval env phi d Gamma (EForall A b) <=>
    source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma b`,
  REWRITE_TAC[SOURCE_CTXOKS; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_LEAF_MEMBER\n%!";;
let SOURCE_LEAF_MEMBER = prove
 (`!S cval env phi d Gamma e i ty rho.
    source_ctxOkS S cval env phi d Gamma e /\ source_leavesGr S cval env phi d e rho /\
    GSat S cval env Gamma phi rho /\ MEM (i,ty) (source_fvarLeaves e) ==>
    source_gradedTy S cval env phi rho (source_readAt d ty) /\
    st_mem S (rho (d-1-i)) (interp S cval env (source_readAt d ty) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTXOKS; SOURCE_LEAVESGR] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];
    SUBGOAL_THEN `?A. ctx_lookup Gamma (d-1-i) = SOME A /\
      !rho. GSat S cval env Gamma phi rho ==>
        interp S cval env (source_readAt d ty) phi rho = interp S cval env A phi (shiftE (SUC (d-1-i)) 0 rho)`
      (CHOOSE_THEN STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];
       ASM_SIMP_TAC[] THEN ASM_MESON_TAC[GSAT_LOOKUP]]]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_READ_NEXT\n%!";;
let SOURCE_READ_NEXT = prove
 (`!d ty. source_fvarRange ty <= d /\ source_bvarBound ty = 0 ==>
    source_readAt (SUC d) ty = liftN 1 0 (source_readAt d ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ty:kexpr`; `d:num`; `1`; `0`] SOURCE_CLOSE_ADD) THEN
  ASM_REWRITE_TAC[LE_0; ADD_CLAUSES; ONE]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_OFFSET_SPLIT\n%!";;
let SOURCE_OFFSET_SPLIT = prove
 (`!i d. i < d ==> d = i + SUC (d-1-i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS] THEN DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ADD_CLAUSES; SUC_SUB1; ADD_SUB2]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_FROM_LOOKUP\n%!";;
let SOURCE_CTX_FROM_LOOKUP = prove
 (`!S cval env phi d Gamma e. LENGTH Gamma = d /\ source_wscoped d e /\ source_leavesBounded e /\
    (!i ty. MEM (i,ty) (source_fvarLeaves e) ==> ctx_lookup Gamma (d-1-i) = SOME (source_readAt i ty)) ==>
    source_ctxOkS S cval env phi d Gamma e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTXOKS; SOURCE_LEAVES_BOUNDED] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < d /\ source_wscoped i ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LEAF_SCOPED];
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `source_readAt i ty` THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_readAt d ty = liftN (SUC(d-1-i)) 0 (source_readAt i ty)` SUBST1_TAC THENL
     [REWRITE_TAC[SOURCE_READ_AT] THEN
      MP_TAC(ISPECL [`ty:kexpr`; `i:num`; `SUC(d-1-i)`; `0`] SOURCE_CLOSE_ADD) THEN
      SUBGOAL_THEN `i + SUC(d-1-i) = d` ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_OFFSET_SPLIT];
        SUBGOAL_THEN `source_fvarRange ty <= i /\ source_bvarBound ty = 0` STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[SOURCE_WSCOPED_RANGE]; ASM_REWRITE_TAC[LE_0]]];
      REWRITE_TAC[INTERP_LIFTN]]]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_NEXT_INDEX\n%!";;
let SOURCE_NEXT_INDEX = prove
 (`!d i. i < d ==> SUC d - 1 - i = SUC(d-1-i)`,
  MESON_TAC[REWRITE_RULE[ADD_CLAUSES] (SPECL [`d:num`; `i:num`; `0`] SOURCE_OFFSET_SUC)]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_SHIFTE_ADD_FUN\n%!";;
let SOURCE_SHIFTE_ADD_FUN = prove
 (`!n rho:num->V. shiftE n 0 (shiftE 1 0 rho) = shiftE (SUC n) 0 rho`,
  REWRITE_TAC[FUN_EQ_THM; SHIFTE_ADD_1]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_SHIFTE_PUSH_FUN\n%!";;
let SOURCE_SHIFTE_PUSH_FUN = prove
 (`!x:V rho. shiftE 1 0 (vpush x rho) = rho`,
  REWRITE_TAC[FUN_EQ_THM; SHIFTE_ZERO_PUSH]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_WEAKEN\n%!";;
let SOURCE_CTX_WEAKEN = prove
 (`!S cval env phi d Gamma e A. source_ctxOkS S cval env phi d Gamma e /\ source_leavesBounded e ==>
    source_ctxOkS S cval env phi (SUC d) (CONS A Gamma) e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTXOKS; SOURCE_LEAVES_BOUNDED; LENGTH] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < d /\ source_wscoped i ty /\ ?B. ctx_lookup Gamma (d-1-i) = SOME B /\
    !rho. GSat S cval env Gamma phi rho ==> interp S cval env (source_readAt d ty) phi rho =
      interp S cval env B phi (shiftE (SUC(d-1-i)) 0 rho)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];
    CONJ_TAC THENL [ASM_MESON_TAC[LT_SUC; LT]; ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `B:kexpr` THEN ASM_SIMP_TAC[SOURCE_NEXT_INDEX; ctx_lookup; NOT_SUC; SUC_SUB1] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_fvarRange ty <= d /\ source_bvarBound ty = 0` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; LE_TRANS; LT_IMP_LE];
      ASM_SIMP_TAC[SOURCE_READ_NEXT; INTERP_LIFTN] THEN
      SUBGOAL_THEN `GSat S cval env Gamma phi (shiftE 1 0 rho)` ASSUME_TAC THENL
       [ASM_MESON_TAC[GSat]; ASM_SIMP_TAC[SOURCE_SHIFTE_ADD_FUN]]]]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_LEAVES_GR_WEAKEN\n%!";;
let SOURCE_LEAVES_GR_WEAKEN = prove
 (`!S cval env phi d Gamma e rho x.
    source_ctxOkS S cval env phi d Gamma e /\ source_leavesBounded e /\ source_leavesGr S cval env phi d e rho ==>
    source_leavesGr S cval env phi (SUC d) e (vpush x rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTXOKS; SOURCE_LEAVES_BOUNDED; SOURCE_LEAVESGR] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange ty <= d /\ source_bvarBound ty = 0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; LE_TRANS; LT_IMP_LE];
    ASM_SIMP_TAC[SOURCE_READ_NEXT; SOURCE_GRADEDTY; GRADED_LIFTN; INTERP_LIFTN; SOURCE_SHIFTE_PUSH_FUN] THEN
    ASM_MESON_TAC[SOURCE_GRADEDTY]]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_INSTANTIATE\n%!";;
let SOURCE_CTX_INSTANTIATE = prove
 (`!S cval env phi d Gamma body v k.
    source_ctxOkS S cval env phi d Gamma body /\ source_ctxOkS S cval env phi d Gamma v ==>
    source_ctxOkS S cval env phi d Gamma (source_inst1 v k body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTXOKS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`body:kexpr`; `v:kexpr`; `k:num`; `(i:num,ty:kexpr)`] SOURCE_INSTANTIATE_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_LEAVES_GR_INSTANTIATE\n%!";;
let SOURCE_LEAVES_GR_INSTANTIATE = prove
 (`!S cval env phi d body v k rho.
    source_leavesGr S cval env phi d body rho /\ source_leavesGr S cval env phi d v rho ==>
    source_leavesGr S cval env phi d (source_inst1 v k body) rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LEAVESGR] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`body:kexpr`; `v:kexpr`; `k:num`; `(i:num,ty:kexpr)`] SOURCE_INSTANTIATE_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_NEW_VAR\n%!";;
let SOURCE_CTX_NEW_VAR = prove
 (`!S cval env phi d Gamma A.
    source_ctxOkS S cval env phi d Gamma A /\ source_frame d A ==>
    source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (EFVar d A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) A` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_WEAKEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_CTXOKS; SOURCE_FVARLEAVES; MEM; PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[SUC_SUB1; SUB_REFL; LT] THEN EXISTS_TAC `source_readAt d A` THEN
      REWRITE_TAC[ctx_lookup; GSYM ONE] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[SOURCE_READ_NEXT; SOURCE_WSCOPED_RANGE; INTERP_LIFTN];
      ASM_MESON_TAC[]]]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_LEAVES_GR_NEW_VAR\n%!";;
let SOURCE_LEAVES_GR_NEW_VAR = prove
 (`!S cval env phi d Gamma A rho x.
    source_ctxOkS S cval env phi d Gamma A /\ source_frame d A /\
    source_leavesGr S cval env phi d A rho /\ source_gradedTy S cval env phi rho (source_readAt d A) ==>
    source_leavesGr S cval env phi (SUC d) (EFVar d A) (vpush x rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) A (vpush x rho)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAVES_GR_WEAKEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_LEAVESGR; SOURCE_FVARLEAVES; MEM; PAIR_EQ] THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SOURCE_READ_NEXT; SOURCE_WSCOPED_RANGE; SOURCE_GRADEDTY; GRADED_LIFTN; INTERP_LIFTN; SOURCE_SHIFTE_PUSH_FUN] THEN
      ASM_MESON_TAC[SOURCE_GRADEDTY]; ASM_MESON_TAC[]]]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_CTX_OPEN\n%!";;
let SOURCE_CTX_OPEN = prove
 (`!S cval env phi d Gamma A body.
    source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\
    source_frame d A /\ source_leavesBounded body ==>
    source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 body)`,
  MESON_TAC[SOURCE_CTX_INSTANTIATE; SOURCE_CTX_WEAKEN; SOURCE_CTX_NEW_VAR]);;
let () = Printf.printf "[SOURCE CONTEXT] SOURCE_LEAVES_GR_OPEN\n%!";;
let SOURCE_LEAVES_GR_OPEN = prove
 (`!S cval env phi d Gamma A body rho x.
    source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\
    source_frame d A /\ source_leavesBounded body /\ source_leavesGr S cval env phi d A rho /\
    source_leavesGr S cval env phi d body rho /\ source_gradedTy S cval env phi rho (source_readAt d A) ==>
    source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (vpush x rho)`,
  MESON_TAC[SOURCE_LEAVES_GR_INSTANTIATE; SOURCE_LEAVES_GR_WEAKEN; SOURCE_LEAVES_GR_NEW_VAR]);;

let source_context_theorems = [
  "SOURCE_CTX_NIL_LEAVES",SOURCE_CTX_NIL_LEAVES;
  "SOURCE_CTX_SUB",SOURCE_CTX_SUB;
  "SOURCE_LEAVES_GR_SUB",SOURCE_LEAVES_GR_SUB;
  "SOURCE_CTX_APP",SOURCE_CTX_APP;
  "SOURCE_CTX_LAM",SOURCE_CTX_LAM;
  "SOURCE_CTX_PI",SOURCE_CTX_PI;
  "SOURCE_LEAF_MEMBER",SOURCE_LEAF_MEMBER;
  "SOURCE_READ_NEXT",SOURCE_READ_NEXT;
  "SOURCE_OFFSET_SPLIT",SOURCE_OFFSET_SPLIT;
  "SOURCE_CTX_FROM_LOOKUP",SOURCE_CTX_FROM_LOOKUP;
  "SOURCE_NEXT_INDEX",SOURCE_NEXT_INDEX;
  "SOURCE_SHIFTE_ADD_FUN",SOURCE_SHIFTE_ADD_FUN;
  "SOURCE_SHIFTE_PUSH_FUN",SOURCE_SHIFTE_PUSH_FUN;
  "SOURCE_CTX_WEAKEN",SOURCE_CTX_WEAKEN;
  "SOURCE_LEAVES_GR_WEAKEN",SOURCE_LEAVES_GR_WEAKEN;
  "SOURCE_CTX_INSTANTIATE",SOURCE_CTX_INSTANTIATE;
  "SOURCE_LEAVES_GR_INSTANTIATE",SOURCE_LEAVES_GR_INSTANTIATE;
  "SOURCE_CTX_NEW_VAR",SOURCE_CTX_NEW_VAR;
  "SOURCE_LEAVES_GR_NEW_VAR",SOURCE_LEAVES_GR_NEW_VAR;
  "SOURCE_CTX_OPEN",SOURCE_CTX_OPEN;
  "SOURCE_LEAVES_GR_OPEN",SOURCE_LEAVES_GR_OPEN;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE CONTEXT VERIFIED] %s\n%!" name) source_context_theorems;;
