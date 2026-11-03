(* The source preserves unlisted universe parameters. The legacy reading
   substitution is usable only when the declaration's parameters cover the
   expression and the supplied universe list has the checked length. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Spine_model;;
let SOURCE_LEVEL_PARAMS = new_recursive_definition level_RECURSION
 `(!ks. source_levelParams ks LZero <=> T) /\
  (!ks u. source_levelParams ks (LSucc u) <=> source_levelParams ks u) /\
  (!ks u v. source_levelParams ks (LMax u v) <=> source_levelParams ks u /\ source_levelParams ks v) /\
  (!ks u v. source_levelParams ks (LIMax u v) <=> source_levelParams ks u /\ source_levelParams ks v) /\
  (!ks n. source_levelParams ks (LParam n) <=> MEM n ks)`;;
let SOURCE_EXPR_PARAMS = new_recursive_definition expr_RECURSION
 `(!ks i. source_exprParams ks (EBVar i) <=> T) /\
  (!ks i ty. source_exprParams ks (EFVar i ty) <=> source_exprParams ks ty) /\
  (!ks u. source_exprParams ks (ESort u) <=> source_levelParams ks u) /\
  (!ks c us. source_exprParams ks (EConst c us) <=> ALL (source_levelParams ks) us) /\
  (!ks f a. source_exprParams ks (EApp f a) <=> source_exprParams ks f /\ source_exprParams ks a) /\
  (!ks A b. source_exprParams ks (ELam A b) <=> source_exprParams ks A /\ source_exprParams ks b) /\
  (!ks A B. source_exprParams ks (EForall A B) <=> source_exprParams ks A /\ source_exprParams ks B) /\
  (!ks ty v b. source_exprParams ks (ELet ty v b) <=> source_exprParams ks ty /\ source_exprParams ks v /\ source_exprParams ks b) /\
  (!ks l. source_exprParams ks (ELit l) <=> T) /\
  (!ks sn i e. source_exprParams ks (EProj sn i e) <=> source_exprParams ks e)`;;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_SUBST_GO_LEGACY\n%!";;
let SOURCE_SUBST_GO_LEGACY = prove
 (`!ks us n. MEM n ks /\ LENGTH ks = LENGTH us ==> uc_subst_go ks us n = Level_subst_go ks us n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `us:klevel list` list_CASES) THEN
  REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; UC_SUBST_GO; UC_SUBST_HEAD; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_LEVEL_SUBST_LEGACY\n%!";;
let SOURCE_LEVEL_SUBST_LEGACY = prove
 (`!u ks us. source_levelParams ks u /\ LENGTH ks = LENGTH us ==> uc_subst ks us u = Level_subst ks us u`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LEVEL_PARAMS; UC_SUBST; LEVEL_SUBST] THEN MESON_TAC[SOURCE_SUBST_GO_LEGACY]);;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_LEVELS_MAP_LEGACY\n%!";;
let SOURCE_LEVELS_MAP_LEGACY = prove
 (`!ls ks us. ALL (source_levelParams ks) ls /\ LENGTH ks = LENGTH us ==>
    MAP (uc_subst ks us) ls = MAP (Level_subst ks us) ls`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_LEVEL_SUBST_LEGACY]);;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_INSTANTIATE_LEVELS_LEGACY\n%!";;
let SOURCE_INSTANTIATE_LEVELS_LEGACY = prove
 (`!e ks us. source_exprParams ks e /\ LENGTH ks = LENGTH us ==>
    source_instantiateLevels ks us e = instL ks us e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS; SOURCE_INSTANTIATELEVELS; instL] THEN
  MESON_TAC[SOURCE_LEVEL_SUBST_LEGACY; SOURCE_LEVELS_MAP_LEGACY]);;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_INTERP_LEVELS\n%!";;
let SOURCE_INTERP_LEVELS = prove
 (`!e S cval env phi rho ks us. source_exprParams ks e /\ LENGTH ks = LENGTH us ==>
    interp S cval env (source_instantiateLevels ks us e) phi rho =
    interp S cval env e (Level_substFn phi ks us) rho`,
  SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY; INTERP_INSTL]);;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_GRADED_LEVELS\n%!";;
let SOURCE_GRADED_LEVELS = prove
 (`!e S cval env phi rho ks us. source_exprParams ks e /\ LENGTH ks = LENGTH us ==>
    (GradedDenoted S cval env (source_instantiateLevels ks us e) phi rho <=>
     GradedDenoted S cval env e (Level_substFn phi ks us) rho)`,
  SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY; GRADED_INSTL]);;
let () = Printf.printf "[SOURCE PARAMETERS] SOURCE_UNLISTED_PARAMETER_PRESERVED\n%!";;
let SOURCE_UNLISTED_PARAMETER_PRESERVED = prove
 (`!n. uc_subst [] [] (LParam n) = LParam n /\ Level_subst [] [] (LParam n) = LZero`,
  REWRITE_TAC[UC_SUBST; UC_SUBST_GO; LEVEL_SUBST; LEVEL_SUBST_GO]);;
let source_parameters_theorems = [
  "SOURCE_SUBST_GO_LEGACY",SOURCE_SUBST_GO_LEGACY;
  "SOURCE_LEVEL_SUBST_LEGACY",SOURCE_LEVEL_SUBST_LEGACY;
  "SOURCE_LEVELS_MAP_LEGACY",SOURCE_LEVELS_MAP_LEGACY;
  "SOURCE_INSTANTIATE_LEVELS_LEGACY",SOURCE_INSTANTIATE_LEVELS_LEGACY;
  "SOURCE_INTERP_LEVELS",SOURCE_INTERP_LEVELS;
  "SOURCE_GRADED_LEVELS",SOURCE_GRADED_LEVELS;
  "SOURCE_UNLISTED_PARAMETER_PRESERVED",SOURCE_UNLISTED_PARAMETER_PRESERVED;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE PARAMETERS VERIFIED] %s\n%!" name) source_parameters_theorems;;
