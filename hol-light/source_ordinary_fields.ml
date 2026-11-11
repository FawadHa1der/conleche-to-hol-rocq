(* All ordinary fields returned by the actual positivity loop carry the
   no-occurrence fact used by the constructor-carrier construction. *)
open Con_leche;;
open Source_inference;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_ordinary_walk;;
let SOURCE_KIND_ORDINARY_EXACT = prove
 (`!k. source_kindOrdinary k <=> k=SourceOrdinary`,
  MATCH_MP_TAC source_nest_kind_INDUCT THEN REWRITE_TAC[SOURCE_KIND_ORDINARY;distinctness "source_nest_kind"]);;
let SOURCE_NEST_FIELDS_ORDINARY_NO_OCC = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st'.
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   ALL source_kindOrdinary ks ==>
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)nds`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL];
    ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  SUBGOAL_THEN `FST(q:source_nest_kind#(kexpr#source_nest_state))=SourceOrdinary /\
    ALL source_kindOrdinary(FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL;SOURCE_KIND_ORDINARY_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `base+j`;`0`;`a0:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
       SOURCE_NEST_POS_ORDINARY_NO_OCC) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(prog:source_nest_hole list)))a)(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
      `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR];
    ASM_MESON_TAC[ALL]]);;
let source_ordinary_fields_theorems = [
 "SOURCE_KIND_ORDINARY_EXACT",SOURCE_KIND_ORDINARY_EXACT;
 "SOURCE_NEST_FIELDS_ORDINARY_NO_OCC",SOURCE_NEST_FIELDS_ORDINARY_NO_OCC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY FIELDS VERIFIED] %s\n%!" name)source_ordinary_fields_theorems;;
