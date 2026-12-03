(* The named leaf's retained key uses the exact descendant valuation,
   including the source branch that drops the enclosing stack. *)
open Con_leche;;
open Source_stored_key_reading;;
open Source_stored_group_relation;;
open Source_stored_group_values;;
open Source_recursive_frame_shift;;
open Source_positivity_tree;;
open Source_positivity_node_frames;;
open Source_positivity_binding_goal;;
open Source_positivity_readback_context;;
open Source_frame;;
open Source_member_holes;;
let SOURCE_GROUP_KEY_FRAME_LOWER = prove
 (`!S cval env phi hi k ds rho. ALL(source_frame hi)ds ==>
   source_groupKeyFrame S cval env phi(hi+k)ds rho=
    source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`hi:num`;`k:num`;
   `ds:kexpr list`;`rho:num->V`]SOURCE_GROUP_KEY_FRAME_DROP) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_GROUP_KEY_FRAME]);;
let SOURCE_DROP_FRAME_ADDED_PREFIX = prove
 (`!xs:V list. !n rho. source_dropFrame(n+LENGTH xs)(source_consValues xs rho)=source_dropFrame n rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_DROP_FRAME] THEN
  X_GEN_TAC `i:num` THEN ONCE_REWRITE_TAC[AC ADD_AC `i+(n+k)=k+(i+n)`] THEN
  REWRITE_TAC[SOURCE_CONS_VALUES_OUTER]);;
let SOURCE_POS_DESCENDANT_KEY_FRAME = prove
 (`!S cval env phi r ctx base prog us ds grp D psi params X sigma u.
   source_posNodeFrame r env ctx u /\ source_posNodeBindings ctx base u /\
   source_posOcc u=source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list) ==>
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH prog)+LENGTH grp)(source_keyArgs(source_posKey u))
    (source_consValues(source_lfpGroupValues S D psi params X grp)sigma)=
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc u)))(source_keyArgs(source_posKey u))
    (if source_posAnc u=[] then source_dropFrame(LENGTH prog)sigma
     else source_consValues(source_lfpGroupValues S D psi params X grp)sigma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `source_posAnc u=[]` THENL
   [SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx 0))(source_keyArgs(source_posKey u))` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT2(REWRITE_RULE[SOURCE_POS_NODE_BINDINGS]
       (ASSUME `source_posNodeBindings ctx base u`))) THEN
      ASM_REWRITE_TAC[LENGTH;GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[LENGTH] THEN
    SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)=
     source_hiAt ctx 0+(LENGTH prog+LENGTH grp)` SUBST1_TAC THENL
     [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_GROUP_KEY_FRAME_LOWER] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL[`source_lfpGroupValues S D psi params X(grp:(kname#kexpr)list)`;
     `LENGTH(prog:source_nest_hole list)`;`sigma:num->V`]SOURCE_DROP_FRAME_ADDED_PREFIX) THEN
    REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH];
    SUBGOAL_THEN `source_posAnc u=source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_NODE_FRAME];ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI]]]);;
let source_positivity_descendant_key_frame_theorems=[
 "SOURCE_GROUP_KEY_FRAME_LOWER",SOURCE_GROUP_KEY_FRAME_LOWER;
 "SOURCE_DROP_FRAME_ADDED_PREFIX",SOURCE_DROP_FRAME_ADDED_PREFIX;
 "SOURCE_POS_DESCENDANT_KEY_FRAME",SOURCE_POS_DESCENDANT_KEY_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY DESCENDANT KEY FRAME VERIFIED] %s\n%!" name)source_positivity_descendant_key_frame_theorems;;
