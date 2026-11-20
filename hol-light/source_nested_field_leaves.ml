(* The executed ordinary and active-hole cases produce the strengthened
   induction result used by the uniform nested telescope assembly. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_family;;
open Set_model_ops;;
open Source_nested_bound_invariant;;
open Source_recursive_leaf_access;;
let SOURCE_NESTED_FIELD_CONCLUSION = new_definition
 `source_nestedFieldConclusion S cval env phi ctx w prog d nf q rel <=>
   (~(w=0) ==> source_fieldPt S cval env phi rel(source_readAt d nf)) /\
   ?B. source_fieldAcc S cval env phi w q rel B(source_readAt d nf) /\
    (!rho. source_smallAt S w(B rho)) /\ source_nestedBoundInvariant ctx prog d nf B`;;
let SOURCE_NESTED_ORDINARY_CONCLUSION = prove
 (`!S cval env phi rel w r fuel ctx prog d kb e st nf st'.
   SetTheory S /\ source_whnfFrames r env /\ source_frame d e /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))) /\
   source_nestPos r env ctx fuel prog d kb e st=INR(SourceOrdinary,(nf,st')) ==>
   source_nestedFieldConclusion S cval env phi ctx w prog d nf(source_closedOccurrence ctx prog d)rel`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rel:(num->V)->(num->V)->bool`;`w:num`;`r:source_calls`;`fuel:num`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`nf:kexpr`;`st':source_nest_state`]
   SOURCE_CHECKED_ORDINARY_ACCESS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\rho:num->V. st_empty S` THEN ASM_REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT_CONST;SOURCE_SMALL_AT] THEN
  ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY]);;
let SOURCE_NESTED_HOLE_CONCLUSION = prove
 (`!S cval env phi rel w r fuel ctx prog d kb e st out nf i ty.
   SetTheory S /\ source_whnfFrames r env /\ source_frame d e /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))) /\
   source_call_whnf r env d e=INR nf /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))nf /\
   getAppFn nf=EFVar i ty /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR out /\
   (~(w=0) ==> source_occPtFree S(source_closedOccurrence ctx prog d)rel) ==>
   source_nestedFieldConclusion S cval env phi ctx w prog d(FST(SND out))(source_closedOccurrence ctx prog d)rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rel:(num->V)->(num->V)->bool`;`w:num`;`r:source_calls`;`fuel:num`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
   `out:source_nest_kind#(kexpr#source_nest_state)`;`nf:kexpr`;`i:num`;`ty:kexpr`]
   SOURCE_CHECKED_HOLE_ACCESS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `\rho:num->V. c_unit(st_core S)` THEN ASM_REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT_CONST] THEN
  REWRITE_TAC[SOURCE_SMALL_AT] THEN DISCH_TAC THEN REWRITE_TAC[c_unit;st_mem] THEN
  MATCH_MP_TAC C_TG_SING_MEM THEN ASM_SIMP_TAC[GSYM SET_THEORY;st_tg;C_TG_POS] THEN
  MP_TAC(SPECL[`S:st_ops`;`w:num`]SOURCE_SMALL_PT) THEN
  ASM_REWRITE_TAC[SOURCE_SMALL_AT;st_mem;st_pt;st_tg]);;
let source_nested_field_leaves_theorems=[
 "SOURCE_NESTED_ORDINARY_CONCLUSION",SOURCE_NESTED_ORDINARY_CONCLUSION;
 "SOURCE_NESTED_HOLE_CONCLUSION",SOURCE_NESTED_HOLE_CONCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED FIELD LEAVES VERIFIED] %s\n%!" name)source_nested_field_leaves_theorems;;
