(* Exact bounded identity-wrapper and Pi-reader commutation. Substitution
   may expose a constant only at the replaced bound-variable head. *)
open Con_leche;;
open Source_syntax;;
open Source_prop_read;;
open Source_prop_inst;;
let source_reader_match_case_tac : tactic = fun (asl,w as g) ->
  let tm=find_term (fun tm -> let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2) w in
  let scrutinee=hd(snd(strip_comb tm)) in
  let h,args=strip_comb scrutinee in
  let scrutinee=if is_const h && fst(dest_const h)="SOME" && length args=1 then hd args else scrutinee in
  let ty=type_of scrutinee in
  let ctor,args=dest_type ty in
  let ct = if ctor="option" then cases "option" else
           if ty=`:constant_info` then cases "constant_info" else
           if ty=`:kexpr` then cases "kexpr" else
           if ctor="prod" then PAIR_SURJECTIVE else failwith "reader match type" in
  STRUCT_CASES_TAC(ISPEC scrutinee ct) g;;
let SOURCE_UNWRAP_INST = prove
 (`!env fuel e v k. source_unwrapIdDefs env fuel (source_inst1 v k e)=source_inst1 v k (source_unwrapIdDefs env fuel e) \/
    getAppFn (source_unwrapIdDefs env fuel e)=EBVar k`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS]; ALL_TAC] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `?c us. getAppFn e=EConst c us` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:kname` (X_CHOOSE_THEN `us:klevel list` ASSUME_TAC));
    MATCH_MP_TAC SOURCE_UNWRAP_NONCONST_INST THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `getAppFn (source_inst1 v k e)=EConst c us /\
    getAppArgs (source_inst1 v k e)=MAP (source_inst1 v k) (getAppArgs e)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_APP_INST_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS] THEN ASM_REWRITE_TAC[LENGTH_MAP] THEN
  REPEAT(source_reader_match_case_tac THEN REWRITE_TAC[]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_GET_D_MAP]);;
let SOURCE_PEEL_SUCC = prove
 (`!env n e. source_peelPisW env (SUC n) e =
    match source_unwrapIdDefs env 4 e with EForall A b -> source_peelPisW env n b | _ -> NONE`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PEEL_PIS_W] THEN
  REWRITE_TAC[num_CONV `4`; SOURCE_UNWRAP_ID_DEFS; getAppFn]);;
let SOURCE_PEEL_SORT_INST = prove
 (`!env n e v k u. source_peelPisW env n e=SOME (ESort u) ==>
    source_peelPisW env n (source_inst1 v k e)=SOME (ESort u)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PEEL_PIS_W; injectivity "option"] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`env:kenv`;`4`;`e:kexpr`;`v:kexpr`;`k:num`] SOURCE_UNWRAP_INST) THEN
    ASM_REWRITE_TAC[SOURCE_INST1; getAppFn; distinctness "kexpr"]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PEEL_SUCC] THEN
  MP_TAC(SPECL [`env:kenv`;`4`;`e:kexpr`;`v:kexpr`;`k:num`] SOURCE_UNWRAP_INST) THEN
  STRUCT_CASES_TAC(ISPEC `source_unwrapIdDefs env 4 e` (cases "kexpr")) THEN
  REWRITE_TAC[getAppFn; distinctness "kexpr"; distinctness "option"; SOURCE_INST1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RESIDUAL_INST = prove
 (`!env n e v k pw. source_residualPW (source_peelPisW env n e)=SOME pw ==>
    source_residualPW (source_peelPisW env n (source_inst1 v k e))=SOME pw`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`source_peelPisW env n e`;`pw:(kname list) option`] SOURCE_RESIDUAL_PW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:klevel` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_peelPisW env n (source_inst1 v k e)=SOME (ESort u)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PEEL_SORT_INST THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[SOURCE_RESIDUAL_PW]]);;
let source_prop_wrappers_theorems = [
 "SOURCE_UNWRAP_INST",SOURCE_UNWRAP_INST;
 "SOURCE_PEEL_SUCC",SOURCE_PEEL_SUCC;
 "SOURCE_PEEL_SORT_INST",SOURCE_PEEL_SORT_INST;
 "SOURCE_RESIDUAL_INST",SOURCE_RESIDUAL_INST];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP WRAPPERS VERIFIED] %s\n%!" name) source_prop_wrappers_theorems;;
