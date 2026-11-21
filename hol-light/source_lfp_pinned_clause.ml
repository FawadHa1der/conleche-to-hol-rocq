(* TargetNestKit's actual stored clause at the true instance's index sets. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_nested_data;;
open Set_model_nested_indices;;
open Source_lfp_nested_clause;;
open Source_stored_lfp_data;;
let SOURCE_LFP_PINNED_CLAUSE = new_definition
 `source_lfpPinnedClause S D phi is = CNestClause(source_lfpLevel D phi)(source_lfpWidth D)is
   (source_lfpOperator D phi)(source_lfpFit S D phi)(source_lfpInjection D phi)`;;
let SOURCE_LFP_PINNED_DATA = prove
 (`!S D phi is.
   c_ncLevel(source_lfpPinnedClause S D phi is)=source_lfpLevel D phi /\
   c_ncWidth(source_lfpPinnedClause S D phi is)=source_lfpWidth D /\
   c_ncIndices(source_lfpPinnedClause S D phi is)=is /\
   c_ncOp(source_lfpPinnedClause S D phi is)=source_lfpOperator D phi /\
   c_ncFit(source_lfpPinnedClause S D phi is)=source_lfpFit S D phi /\
   c_ncInj(source_lfpPinnedClause S D phi is)=source_lfpInjection D phi`,
  REWRITE_TAC[SOURCE_LFP_PINNED_CLAUSE;C_NC_LEVEL;C_NC_WIDTH;C_NC_INDICES;C_NC_OP;C_NC_FIT;C_NC_INJ]);;
let SOURCE_LFP_PINNED_OK = prove
 (`!S D phi params is. SetTheory S /\ source_lfpCore S D /\ source_lfpParamSat S D phi params /\
   (!m. m<source_lfpWidth D ==> source_lfpIndexSpace S D phi params m=is m) ==>
   c_ncOk(st_core S)(source_lfpPinnedClause S D phi is)params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_NC_OK;SOURCE_LFP_PINNED_DATA] THEN
  MATCH_MP_TAC C_SCLAUSE_INDEX_TRANSFER THEN EXISTS_TAC `source_lfpIndexSpace S D phi params` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_NESTED_CLAUSE THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_PINNED_CARRIER = prove
 (`!S D phi params is m. SetTheory S /\ m<source_lfpWidth D /\
   (!n. n<source_lfpWidth D ==> is n=source_lfpIndexSpace S D phi params n) ==>
   c_ncCarrier(st_core S)(source_lfpPinnedClause S D phi is)params m=source_lfpCarrier S D phi params m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_NC_CARRIER;SOURCE_LFP_PINNED_DATA;SOURCE_LFP_CARRIER] THEN
  MATCH_MP_TAC C_LFPTUPLE_CONGR THEN ASM_REWRITE_TAC[GSYM SET_THEORY]);;
let source_lfp_pinned_clause_theorems=[
 "SOURCE_LFP_PINNED_DATA",SOURCE_LFP_PINNED_DATA;
 "SOURCE_LFP_PINNED_OK",SOURCE_LFP_PINNED_OK;
 "SOURCE_LFP_PINNED_CARRIER",SOURCE_LFP_PINNED_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LFP PINNED CLAUSE VERIFIED] %s\n%!" name)source_lfp_pinned_clause_theorems;;
