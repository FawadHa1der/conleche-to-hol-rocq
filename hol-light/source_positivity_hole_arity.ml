(* The source's executed full-arity guard selects the complete stored
   index telescope, both for root members and for computed owner holes. *)
open Con_leche;;
open Source_positivity_hole_members;;
open Source_positivity_owner_hole;;
open Source_recursive_root_occurrences;;
open Source_parameter_key_context;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
let SOURCE_POS_ROOT_HOLE_ARITY = prove
 (`!D env ctx prog slot h n.
   source_lfpFormerSyntax D env /\ source_ctxFind ctx=Env_find env /\
   source_lfpNames D=source_ctxNames ctx /\ LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams D) /\
   slot<source_hiAt ctx 0 /\ source_nestHoleAt ctx prog slot=SOME h /\
   n+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   n=LENGTH(source_lfpIndices D(source_lfpMember D(source_keyName(source_holeKey h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=slot /\ source_nestHoleAt ctx[]slot=SOME h` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE;SOURCE_NEST_ROOT_LOOKUP];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL;SOURCE_ROOT_HOLES;
    SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME;ASSUME `source_ctxNumParams ctx<=slot`]
   (ASSUME `source_nestHoleAt ctx[]slot=SOME h`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM name(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`name:kname`]SOURCE_LFP_MEMBER_ARITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `n+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))` THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME] THEN MESON_TAC[ADD_SYM;EQ_ADD_RCANCEL]);;
let SOURCE_POS_OWNER_HOLE_ARITY = prove
 (`!S D env cval phi roots ctx rows b i owner h vars rho n.
   source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST(source_posGroup(source_posIndexedNode rows owner))) <=> MEM name(source_lfpNames D)) /\
   source_posOwnerOrigin roots ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
    (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))vars rho /\
   n+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   n=LENGTH(source_lfpIndices D(source_lfpMember D(source_keyName(source_holeKey h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`roots:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_DATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames D) /\ source_lfpFormerSyntax D env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_keyArgs(source_posKey(source_posIndexedNode rows owner)))=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
     (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
     (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))vars rho`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`FST(p:kname#kexpr)`]SOURCE_LFP_MEMBER_ARITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `n+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))` THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME] THEN MESON_TAC[ADD_SYM;EQ_ADD_RCANCEL]);;
let source_positivity_hole_arity_theorems=[
 "SOURCE_POS_ROOT_HOLE_ARITY",SOURCE_POS_ROOT_HOLE_ARITY;
 "SOURCE_POS_OWNER_HOLE_ARITY",SOURCE_POS_OWNER_HOLE_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY HOLE ARITY VERIFIED] %s\n%!" name)source_positivity_hole_arity_theorems;;
