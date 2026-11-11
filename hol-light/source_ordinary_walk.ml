(* Ordinary outputs of the actual fueled positivity walk are occurrence-free.
   This includes normalized Pi fields, rather than just the cheap first branch. *)
open Con_leche;;
open Source_inference;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_frames;;
open Source_nest_walk;;
open Source_ordinary_positivity;;
let SOURCE_NEST_CONTAINER_FST = prove
 (`!ctx r env rec prog kb n us args st q.
   source_nestCont ctx r env rec prog kb n us args st=INR q ==>
   FST q=SourceNested(~(kb=0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_NEST_CONTAINER_KIND THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`n:kname`;`us:klevel list`;`args:kexpr list`;`st:source_nest_state`;`SND(q:source_nest_kind#source_nest_state)`] THEN
  ASM_REWRITE_TAC[PAIR]);;
let SOURCE_NEST_POS_ORDINARY_NO_OCC = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_nestPos r env ctx fuel prog dep kb e st=INR q /\ FST q=SourceOrdinary ==>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(FST(SND q))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) ASSUME_TAC) THEN
  ASM_CASES_TAC `~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w` THEN
  ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
   SOURCE_FAIL;distinctness "sum";injectivity "sum";PAIR_EQ;FST;SND] THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:source_nest_hole`(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)))) THEN
    DISCH_THEN(MP_TAC o AP_TERM `FST:source_nest_kind#(kexpr#source_nest_state)->source_nest_kind`) THEN
    ASM_REWRITE_TAC[FST] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "source_nest_kind"]);
    DISCH_THEN(X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `qc:source_nest_kind#source_nest_state`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    DISCH_THEN(MP_TAC o AP_TERM `FST:source_nest_kind#(kexpr#source_nest_state)->source_nest_kind`) THEN
    ASM_REWRITE_TAC[FST] THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_NEST_CONTAINER_FST) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[distinctness "source_nest_kind"];
    STRUCT_CASES_TAC(ISPEC `getAppFn(a0:kexpr)`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;SOURCE_FAIL;
      distinctness "sum";injectivity "sum";PAIR_EQ] THENL
     [DISCH_THEN(X_CHOOSE_THEN `h:source_nest_hole`(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)))) THEN
      DISCH_THEN(MP_TAC o AP_TERM `FST:source_nest_kind#(kexpr#source_nest_state)->source_nest_kind`) THEN
      ASM_REWRITE_TAC[FST] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "source_nest_kind"]);
      DISCH_THEN(X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `qc:source_nest_kind#source_nest_state`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
      DISCH_THEN(MP_TAC o AP_TERM `FST:source_nest_kind#(kexpr#source_nest_state)->source_nest_kind`) THEN
      ASM_REWRITE_TAC[FST] THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_NEST_CONTAINER_FST) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[distinctness "source_nest_kind"]];
    DISCH_THEN(X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
    POP_ASSUM(SUBST_ALL_TAC o SYM) THEN RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN
    ASM_REWRITE_TAC[FST;SND;SOURCE_NEST_OCC;DE_MORGAN_THM] THEN
    MATCH_MP_TAC SOURCE_ABSTRACT_NO_OCCURRENCE THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `SUC dep`;`SUC kb`;`source_inst1(EFVar dep a0)0 a1`;`st:source_nest_state`;
      `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[]]);;
let source_ordinary_walk_theorems = [
 "SOURCE_NEST_CONTAINER_FST",SOURCE_NEST_CONTAINER_FST;
 "SOURCE_NEST_POS_ORDINARY_NO_OCC",SOURCE_NEST_POS_ORDINARY_NO_OCC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY WALK VERIFIED] %s\n%!" name)source_ordinary_walk_theorems;;
