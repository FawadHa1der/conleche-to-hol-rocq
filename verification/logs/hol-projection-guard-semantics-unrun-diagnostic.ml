(* When the actual projection guard permits elimination from Prop, both the
   selected field and every earlier field used later have evaluated sort zero. *)
open Con_leche;;
open Level_compare;;
open Source_inference;;
open Source_nest_context;;
open Source_projection_syntax;;
let SOURCE_PROJ_GUARD_FOLD_ZERO = prove
 (`!js cty np sorts acc phi.
   Level_eval phi(source_projGuardFold cty np sorts js acc)=0 ==>
   Level_eval phi acc=0 /\
   (!j. MEM j js /\ source_structUsedLater cty np j ==>
    Level_eval phi(source_getDefault sorts j LZero)=0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PROJ_GUARD_FOLD;MEM] THENL
   [(fun ((asl,w)as goal)->try MESON_TAC[] goal with Failure _ ->
      Printf.printf "[GUARD FOLD RESIDUAL] %s\n%!"(string_of_term w);
      List.iter(fun(_,th)->Printf.printf "[GUARD FOLD ASSUMPTION] %s\n%!"(string_of_term(concl th)))asl;ALL_TAC goal);
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`cty:kexpr`;`np:num`;`sorts:klevel list`;
      `if source_structUsedLater cty np h then LMax acc(source_getDefault sorts h LZero) else acc`;
      `phi:kname->num`]) THEN
    ASM_REWRITE_TAC[LEVEL_EVAL;LEVEL_MAX_ZERO] THEN (fun ((asl,w)as goal)->try ASM_MESON_TAC[] goal with Failure _ ->
      Printf.printf "[GUARD FOLD RESIDUAL] %s\n%!"(string_of_term w);
      List.iter(fun(_,th)->Printf.printf "[GUARD FOLD ASSUMPTION] %s\n%!"(string_of_term(concl th)))asl;ALL_TAC goal)]);;
let SOURCE_STRUCT_PROJ_GUARD_ZERO = prove
 (`!cty np nf sorts i phi.
   i<nf /\ Level_eval phi(source_getDefault(source_structProjGuards cty np nf sorts)i LZero)=0 ==>
   Level_eval phi(source_getDefault sorts i LZero)=0 /\
   (!j. j<i /\ source_structUsedLater cty np j ==>
    Level_eval phi(source_getDefault sorts j LZero)=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Level_eval phi(source_projGuardFold cty np sorts(list_of_seq I i)
    (source_getDefault sorts i LZero))=0` ASSUME_TAC THENL
   [UNDISCH_TAC `Level_eval phi(source_getDefault(source_structProjGuards cty np nf sorts)i LZero)=0` THEN
    ASM_SIMP_TAC[SOURCE_STRUCT_PROJ_GUARDS;SOURCE_GET_DEFAULT;LENGTH_MAP;LENGTH_LIST_OF_SEQ;
      EL_MAP;EL_LIST_OF_SEQ;I_THM];ALL_TAC] THEN
  MP_TAC(SPECL[`list_of_seq I i`;`cty:kexpr`;`np:num`;`sorts:klevel list`;
    `source_getDefault sorts i LZero`;`phi:kname->num`]SOURCE_PROJ_GUARD_FOLD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM j(list_of_seq I i)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_EL] THEN EXISTS_TAC `j:num` THEN
    ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ;I_THM];ASM_MESON_TAC[]]);;
let SOURCE_PROP_PROJECTION_GUARD_ZERO = prove
 (`!entry cty np nf sorts i us phi.
   i<nf /\ source_pe_fieldsort entry=source_getDefault(source_structProjGuards cty np nf sorts)i LZero /\
   uc_equiv(source_pe_structsort entry)LZero=SOME T /\ source_entryFireOk entry us ==>
   Level_eval(\n. Level_eval phi(uc_subst_go(source_pe_levelparams entry)us n))
    (source_getDefault sorts i LZero)=0 /\
   (!j. j<i /\ source_structUsedLater cty np j ==>
    Level_eval(\n. Level_eval phi(uc_subst_go(source_pe_levelparams entry)us n))
     (source_getDefault sorts j LZero)=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_STRUCT_PROJ_GUARD_ZERO THEN EXISTS_TAC `nf:num` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `uc_equiv(uc_subst(source_pe_levelparams entry)us(source_pe_fieldsort entry))LZero=SOME T`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ENTRY_FIRE_OK];ALL_TAC] THEN
  MP_TAC(SPEC `phi:kname->num`(MATCH_MP
    (SPECL[`uc_subst(source_pe_levelparams entry)us(source_pe_fieldsort entry)`;`LZero`]UC_EQUIV_SOUND)
    (ASSUME `uc_equiv(uc_subst(source_pe_levelparams entry)us(source_pe_fieldsort entry))LZero=SOME T`))) THEN
  ASM_REWRITE_TAC[LEVEL_EVAL;UC_EVAL_SUBST]);;
let source_projection_guard_semantics_theorems=[
 "SOURCE_PROJ_GUARD_FOLD_ZERO",SOURCE_PROJ_GUARD_FOLD_ZERO;
 "SOURCE_STRUCT_PROJ_GUARD_ZERO",SOURCE_STRUCT_PROJ_GUARD_ZERO;
 "SOURCE_PROP_PROJECTION_GUARD_ZERO",SOURCE_PROP_PROJECTION_GUARD_ZERO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION GUARD SEMANTICS VERIFIED] %s\n%!" name)source_projection_guard_semantics_theorems;;
