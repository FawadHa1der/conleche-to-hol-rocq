(* The actual stored operator, rather than a replacement operator, supplies
   the frame-local clause used by nested recursion. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_nested_clause;;
open Source_stored_lfp_data;;
open Source_stored_lfp_access;;
let SOURCE_LFP_NESTED_CLAUSE = prove
 (`!S D phi params. SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params ==>
   c_sClause(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)
    (source_lfpOperator D phi params)(source_lfpFit S D phi params)(source_lfpInjection D phi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_sClause] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CORE_MONO THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_LFP_CORE];
    MATCH_MP_TAC SOURCE_LFP_CORE_CLOSED THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `source_lfpCore S D` THEN REWRITE_TAC[SOURCE_LFP_CORE] THEN
    DISCH_THEN(MP_TAC o SPECL[`phi:kname->num`;`params:num->V`]) THEN
    ASM_REWRITE_TAC[SOURCE_LFP_FIBRE;st_mem;st_app] THEN MESON_TAC[]]);;
let source_lfp_nested_clause_theorems=["SOURCE_LFP_NESTED_CLAUSE",SOURCE_LFP_NESTED_CLAUSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LFP NESTED CLAUSE VERIFIED] %s\n%!" name)source_lfp_nested_clause_theorems;;
