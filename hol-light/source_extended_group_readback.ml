(* Later restored groups preserve an earlier member's exact value. No
   injectivity of packed indices or nonemptiness of its carrier is used. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_readback_context;;
open Source_group_readback_slot;;
open Source_readback_slot;;
let SOURCE_EXTENDED_GROUP_READBACK_SLOT = prove
 (`!S cval env phi ctx prog prefix dt target us ds grp hi j p.
   hi=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\ ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=hi)ds /\
   source_nthOption(grp:(kname#kexpr)list)j=SOME p ==>
   source_posReadback S cval env phi ctx(APPEND prefix(source_posGroupStack ctx prog us ds grp))dt target
    (source_hiAt ctx(LENGTH(APPEND prefix(source_posGroupStack ctx prog us ds grp)))-1-(hi+j))=
   interp S cval env(source_readAt hi(mkAppN(EConst(FST p)us)ds))phi
    (source_posReadback S cval env phi ctx prog dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`source_posGroupStack ctx prog us ds (grp:(kname#kexpr)list)`;
    `prefix:source_nest_hole list`;`dt:num`;`target:num->V`;`hi+j`]SOURCE_NEST_READBACK_SUFFIX_SLOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI;LT_ADD_LCANCEL];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_POS_READBACK] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[SOURCE_POS_READBACK;SOURCE_POS_GROUP_STACK_HI] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`dt:num`;`target:num->V`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`j:num`;`p:kname#kexpr`]
      SOURCE_NEST_GROUP_READBACK_SLOT) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_POS_GROUP_STACK]);;
let source_extended_group_readback_theorems=[
 "SOURCE_EXTENDED_GROUP_READBACK_SLOT",SOURCE_EXTENDED_GROUP_READBACK_SLOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE EXTENDED GROUP READBACK VERIFIED] %s\n%!" name)source_extended_group_readback_theorems;;
