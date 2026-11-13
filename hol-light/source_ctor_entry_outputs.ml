(* Every finite constructor entry selects the actual paired positivity row. *)
open Con_leche;;
open Source_ctor_entry_records;;
let SOURCE_CTOR_ENTRY_OUTPUT = prove
 (`!ctx p outs P cv m j nf closed.
   source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2 P)(MAP source_ms_ctors(source_bs_members p))outs /\
   MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) ==>
   m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   ?ks. source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) /\ P(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`cv:constant_val`;`m:num`;`j:num`;`nf:num`;`closed:kexpr`]
    SOURCE_CTOR_ENTRY_RAW) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ALL2 P(source_ms_ctors(source_blockMemberAt p m))(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `j<LENGTH(source_ms_ctors(source_blockMemberAt p m)) /\
    EL j(source_ms_ctors(source_blockMemberAt p m))=(cv,nf)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(ISPECL[`source_ms_ctors(source_blockMemberAt p m)`;
    `source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
    `P:constant_val#num->source_nest_kind list#kexpr->bool`;`j:num`]SOURCE_ALL2_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `FST(EL j(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]))` THEN
  SUBGOAL_THEN `source_getDefault(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])j([],EBVar 0)=
    EL j(source_getDefault outs m[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN;PAIR]);;
let source_ctor_entry_outputs_theorems=["SOURCE_CTOR_ENTRY_OUTPUT",SOURCE_CTOR_ENTRY_OUTPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ENTRY OUTPUTS VERIFIED] %s\n%!" name)source_ctor_entry_outputs_theorems;;
