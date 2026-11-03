(* Raw telescope arity and semantic fits under term/universe substitution.
   The arity premise is a stored declaration invariant, not a runtime check. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_iota;;
let SOURCE_TELE_ARITY = new_recursive_definition num_RECURSION
 `(!ty. source_teleArity 0 ty <=> T) /\
  (!n ty. source_teleArity (SUC n) ty <=> match ty with EForall A B -> source_teleArity n B | _ -> F)`;;
let SOURCE_TELE_ARITY_PEEL = prove
 (`!n ty. source_teleArity n ty <=> ~(source_peelPis n ty = NONE)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_ARITY; SOURCE_PEEL_PIS; distinctness "option"] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN ASM_REWRITE_TAC[]);;
let SOURCE_TELE_ARITY_INST = prove
 (`!n ty a k. source_teleArity n ty ==> source_teleArity n (inst ty a k)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_ARITY] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN ASM_REWRITE_TAC[inst; SOURCE_TELE_ARITY]);;
let SOURCE_TELE_ARITY_CLOSE = prove
 (`!n ty d k. source_teleArity n ty ==> source_teleArity n (source_closeN d k ty)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_ARITY] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN ASM_REWRITE_TAC[SOURCE_CLOSEN; SOURCE_TELE_ARITY]);;
let SOURCE_TELE_ARITY_INSTANTIATE = prove
 (`!n ty a k. source_teleArity n ty ==> source_teleArity n (source_inst1 a k ty)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_ARITY] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN ASM_REWRITE_TAC[SOURCE_INST1; SOURCE_TELE_ARITY]);;
let SOURCE_TELEFIT_NIL_EQ = prove
 (`!S cval env phi rho ty rest. teleFit S cval env phi rho ty [] rest <=> rest = interp S cval env ty phi rho`,
  MESON_TAC[TELEFIT_NIL_INV; CONJUNCT1 teleFit_RULES]);;
let SOURCE_TELEFIT_PI_EQ = prove
 (`!S cval env phi rho A B x xs rest. teleFit S cval env phi rho (EForall A B) (CONS x xs) rest <=>
    st_mem S x (interp S cval env A phi rho) /\ teleFit S cval env phi (vpush x rho) B xs rest`,
  MESON_TAC[TELEFIT_CONS_INV; CONJUNCT2 teleFit_RULES; injectivity "kexpr"]);;
let SOURCE_INST_PUSH = prove
 (`!S cval env phi a k rho x.
    instE (interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho))) (SUC k) (vpush x rho) =
    vpush x (instE (interp S cval env a phi (shiftE k 0 rho)) k rho)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `interp S cval env a phi (shiftE (SUC k) 0 (vpush x rho)) = interp S cval env a phi (shiftE k 0 rho)` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_SUCC_PUSH]; REWRITE_TAC[FUN_EQ_THM; VPUSH_INSTE]]);;
let SOURCE_TELEFIT_INST = prove
 (`!xs S cval env phi ty a k rho rest. source_teleArity (LENGTH xs) ty ==>
    (teleFit S cval env phi rho (inst ty a k) xs rest <=>
     teleFit S cval env phi (instE (interp S cval env a phi (shiftE k 0 rho)) k rho) ty xs rest)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; SOURCE_TELE_ARITY; SOURCE_TELEFIT_NIL_EQ; INTERP_INST]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[LENGTH; SOURCE_TELE_ARITY] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[inst; SOURCE_TELEFIT_PI_EQ; INTERP_INST; SOURCE_INST_PUSH]);;
let SOURCE_TELEFIT_INST0 = prove
 (`!xs S cval env phi ty a rho rest. source_teleArity (LENGTH xs) ty ==>
    (teleFit S cval env phi rho (inst0 ty a) xs rest <=>
     teleFit S cval env phi (vpush (interp S cval env a phi rho) rho) ty xs rest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[inst0; SOURCE_TELEFIT_INST] THEN
  SUBGOAL_THEN `interp S cval env a phi (shiftE 0 0 rho) = interp S cval env a phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `instE (interp S cval env a phi rho) 0 rho = vpush (interp S cval env a phi rho) rho` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; INSTE_ZERO]; REWRITE_TAC[]]);;
let SOURCE_TELEFIT_LEVELS = prove
 (`!xs S cval env phi rho ty ps us rest. teleFit S cval env phi rho (instL ps us ty) xs rest <=>
    teleFit S cval env (Level_substFn phi ps us) rho ty xs rest`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_TELEFIT_NIL_EQ; INTERP_INSTL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN
  ASM_REWRITE_TAC[instL; SOURCE_TELEFIT_PI_EQ; INTERP_INSTL] THEN
  EQ_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP TELEFIT_CONS_INV) THEN
  REWRITE_TAC[distinctness "kexpr"]);;
let source_telescope_theorems = [
 "SOURCE_TELE_ARITY_PEEL",SOURCE_TELE_ARITY_PEEL;
 "SOURCE_TELE_ARITY_INST",SOURCE_TELE_ARITY_INST;
 "SOURCE_TELE_ARITY_CLOSE",SOURCE_TELE_ARITY_CLOSE;
 "SOURCE_TELE_ARITY_INSTANTIATE",SOURCE_TELE_ARITY_INSTANTIATE;
 "SOURCE_TELEFIT_NIL_EQ",SOURCE_TELEFIT_NIL_EQ;
 "SOURCE_TELEFIT_PI_EQ",SOURCE_TELEFIT_PI_EQ;
 "SOURCE_INST_PUSH",SOURCE_INST_PUSH;
 "SOURCE_TELEFIT_INST",SOURCE_TELEFIT_INST;
 "SOURCE_TELEFIT_INST0",SOURCE_TELEFIT_INST0;
 "SOURCE_TELEFIT_LEVELS",SOURCE_TELEFIT_LEVELS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TELESCOPE VERIFIED] %s\n%!" name) source_telescope_theorems;;
