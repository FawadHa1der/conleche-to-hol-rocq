(* Actual IH opening preserves resolved constructor-stage argument syntax,
   so later recursive names do not alter domains, indices or major reads. *)
open Con_leche;;
open Source_generated_call_data;;
open Source_ctor_domain_reflection;;
let SOURCE_IH_PARTS_RESOLVED = prove
 (`!g t tele w d vs indices env.
   source_ihParts g t tele w d=SOME(vs,indices) /\ source_constsResolve env w ==>
   ALL(source_constsResolve env)vs /\ ALL(source_constsResolve env)indices /\
   ALL(source_constsResolve env)(source_readFields d(MAP source_fvarTypeD vs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;
    injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_openPisAtFvars tele w d=SOME(vs,p2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`tele:num`;`w:kexpr`;`env:kenv`;`d:num`;`vs:kexpr list`;`p2:kexpr`]SOURCE_OPEN_PIS_RESOLVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `indices=source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs p2)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    REWRITE_TAC[GSYM SOURCE_RULE_DROP] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_RESOLVE_ARGS];
    MATCH_MP_TAC SOURCE_RESOLVE_OPENED_FIELD_READINGS THEN
    MAP_EVERY EXISTS_TAC[`tele:num`;`w:kexpr`;`p2:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CALL_ROW_RESOLVED = prove
 (`!g rd x fvs ws q vs indices env.
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_constsResolve env(source_getDefault ws(FST q)(EBVar 0)) /\
   source_constsResolve env(source_getDefault fvs(FST q)(EBVar 0)) ==>
   ALL(source_constsResolve env)(FST(SND(source_callRow g rd x fvs ws q))) /\
   ALL(source_constsResolve env)(FST(SND(SND(source_callRow g rd x fvs ws q)))) /\
   source_constsResolve env(SND(SND(SND(source_callRow g rd x fvs ws q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`;
    `source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;
    `vs:kexpr list`;`indices:kexpr list`;`env:kenv`]SOURCE_IH_PARTS_RESOLVED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `q:num#num#num`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND;ALL_MAP;o_DEF] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT;ALL_MEM];
    MATCH_MP_TAC SOURCE_RESOLVE_READ_AT THEN MATCH_MP_TAC SOURCE_RESOLVE_APPS THEN ASM_REWRITE_TAC[]]);;
let source_call_row_resolution_theorems=["SOURCE_IH_PARTS_RESOLVED",SOURCE_IH_PARTS_RESOLVED;
 "SOURCE_CALL_ROW_RESOLVED",SOURCE_CALL_ROW_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL ROW RESOLUTION VERIFIED] %s\n%!" name)source_call_row_resolution_theorems;;
