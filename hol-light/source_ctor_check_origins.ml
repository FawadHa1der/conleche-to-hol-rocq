(* Every constructor in the actual block loop retains its successful
   individual check with the paired accepted former and exact block flags. *)
open Con_leche;;
open Source_ctor_parameter_fit;;
let SOURCE_SUM_CTORS_CHECK_ORIGINS = prove
 (`!cs r support env name lps np ni s prop large cvTa out.
   source_checkSumCtors r support env name lps np ni s prop large cvTa cs=INR out ==>
   !cv nf. MEM(cv,nf)cs ==> ?q. source_checkSumCtor r support env name lps np ni s prop large cv nf cvTa=INR q`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:constant_val#klevel list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:(constant_val#num)list#(klevel list)list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`] THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(DISJ_CASES_THEN2(SUBST_ALL_TAC o SYM)ASSUME_TAC) THENL
   [EXISTS_TAC `q:constant_val#klevel list` THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[FST;SND]);
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`support:kenv`;`env:kenv`;`name:kname`;`lps:kname list`;
      `np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cvTa:constant_val`;`qs:(constant_val#num)list#(klevel list)list`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`cv:constant_val`;`nf:num`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BLOCK_CTORS_CHECK_ORIGINS = prove
 (`!members r support env p out.
   source_checkBlockCtors r support env p members=INR out ==>
   !ms cvTa. MEM(ms,cvTa)members ==> ?qs.
    source_checkSumCtors r support env(cv_name(source_ms_cvT ms))(source_blockLps p)(source_bs_nP p)
     (source_ms_nIdx ms)(source_bs_resSort p)(source_bs_isProp p)(source_bs_large p)cvTa(source_ms_ctors ms)=INR qs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(constant_val#num)list#(klevel list)list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:((constant_val#num)list)list#((klevel list)list)list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC[`ms:source_member_shape`;`cvTa:constant_val`] THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(DISJ_CASES_THEN2(SUBST_ALL_TAC o SYM)ASSUME_TAC) THENL
   [EXISTS_TAC `q:(constant_val#num)list#(klevel list)list` THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[FST;SND]);
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`support:kenv`;`env:kenv`;`p:source_block_shape`;
      `qs:((constant_val#num)list)list#((klevel list)list)list`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`ms:source_member_shape`;`cvTa:constant_val`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BLOCK_CTOR_CHECK_ORIGIN = prove
 (`!members r support env p out ms cvTa cv nf.
   source_checkBlockCtors r support env p members=INR out /\ MEM(ms,cvTa)members /\ MEM(cv,nf)(source_ms_ctors ms) ==>
   ?q. source_checkSumCtor r support env(cv_name(source_ms_cvT ms))(source_blockLps p)(source_bs_nP p)
     (source_ms_nIdx ms)(source_bs_resSort p)(source_bs_isProp p)(source_bs_large p)cv nf cvTa=INR q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`r:source_calls`;`support:kenv`;`env:kenv`;
    `p:source_block_shape`;`out:((constant_val#num)list)list#((klevel list)list)list`]SOURCE_BLOCK_CTORS_CHECK_ORIGINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`ms:source_member_shape`;`cvTa:constant_val`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `qs:(constant_val#num)list#(klevel list)list`) THEN
  MP_TAC(SPECL[`source_ms_ctors ms`;`r:source_calls`;`support:kenv`;`env:kenv`;`cv_name(source_ms_cvT ms)`;
    `source_blockLps p`;`source_bs_nP p`;`source_ms_nIdx ms`;`source_bs_resSort p`;`source_bs_isProp p`;`source_bs_large p`;
    `cvTa:constant_val`;`qs:(constant_val#num)list#(klevel list)list`]SOURCE_SUM_CTORS_CHECK_ORIGINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`cv:constant_val`;`nf:num`]) THEN ASM_REWRITE_TAC[]);;
let source_ctor_check_origins_theorems=[
 "SOURCE_SUM_CTORS_CHECK_ORIGINS",SOURCE_SUM_CTORS_CHECK_ORIGINS;
 "SOURCE_BLOCK_CTORS_CHECK_ORIGINS",SOURCE_BLOCK_CTORS_CHECK_ORIGINS;
 "SOURCE_BLOCK_CTOR_CHECK_ORIGIN",SOURCE_BLOCK_CTOR_CHECK_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR CHECK ORIGINS VERIFIED] %s\n%!" name)source_ctor_check_origins_theorems;;
