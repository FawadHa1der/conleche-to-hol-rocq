(* The exact generated-recursion stage supplies all stored scopes needed by
   the actual six-slot structural theorem. The semantic model is separate. *)
open Con_leche;;
open Source_structural_knot;;
open Source_rule_rhs_install;;
open Source_rec_scope;;
open Source_rule_scope_install;;
let SOURCE_EMPTY_STRUCTURAL_CORE = prove
 (`!mode. source_callsShift Env_empty(source_core mode) /\ source_callsFrames Env_empty(source_core mode)`,
  GEN_TAC THEN MATCH_MP_TAC SOURCE_STRUCTURAL_CORE THEN
  REWRITE_TAC[SOURCE_SCOPE_EMPTY;SOURCE_RULES_SCOPE_EMPTY;SOURCE_RULE_RHS_EMPTY;SOURCE_PROJECTION_SCOPED;
   ENV_EMPTY;ENV_FINDPROJ;env_tables;find_proj;distinctness "option"]);;
let SOURCE_RECS_PROJECTION_SCOPE = prove
 (`!out find p i env. source_projectionScoped env ==>
   source_projectionScoped(source_consBlockRecsT find p i out env)`,
  REWRITE_TAC[SOURCE_PROJECTION_SCOPED;ENV_FINDPROJ;SOURCE_CONS_BLOCK_RECS_T_TABLES]);;
let SOURCE_GENERATED_STRUCTURAL_SCOPES = prove
 (`!r env p nested params tbl rd ms cvs block out find base.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\
   ALL(source_majorParamScope(source_bs_nP p))ms /\ source_envScoped base /\ source_rulesScoped base /\
   source_ruleRhsScoped base /\ source_projectionScoped base ==>
   source_envScoped(source_consBlockRecsT find p 0 out base) /\
   source_rulesScoped(source_consBlockRecsT find p 0 out base) /\
   source_ruleRhsScoped(source_consBlockRecsT find p 0 out base) /\
   source_projectionScoped(source_consBlockRecsT find p 0 out base)`,
  MESON_TAC[SOURCE_GEN_REC_INSTALLED_SCOPED;SOURCE_GEN_REC_RULES_SCOPE;
   SOURCE_GEN_REC_INSTALLED_RHS_SCOPE;SOURCE_RECS_PROJECTION_SCOPE]);;
let SOURCE_GENERATED_STRUCTURAL_CORE = prove
 (`!r env p nested params tbl rd ms cvs block out find base mode.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\
   ALL(source_majorParamScope(source_bs_nP p))ms /\ source_envScoped base /\ source_rulesScoped base /\
   source_ruleRhsScoped base /\ source_projectionScoped base ==>
   source_callsShift(source_consBlockRecsT find p 0 out base)(source_core mode) /\
   source_callsFrames(source_consBlockRecsT find p 0 out base)(source_core mode)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STRUCTURAL_CORE THEN
  MATCH_MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
   `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
   `block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
   `base:kenv`]SOURCE_GENERATED_STRUCTURAL_SCOPES) THEN ASM_REWRITE_TAC[]);;
let source_installed_structural_theorems=[
 "SOURCE_EMPTY_STRUCTURAL_CORE",SOURCE_EMPTY_STRUCTURAL_CORE;
 "SOURCE_RECS_PROJECTION_SCOPE",SOURCE_RECS_PROJECTION_SCOPE;
 "SOURCE_GENERATED_STRUCTURAL_SCOPES",SOURCE_GENERATED_STRUCTURAL_SCOPES;
 "SOURCE_GENERATED_STRUCTURAL_CORE",SOURCE_GENERATED_STRUCTURAL_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE INSTALLED STRUCTURAL VERIFIED] %s\n%!" name)source_installed_structural_theorems;;
