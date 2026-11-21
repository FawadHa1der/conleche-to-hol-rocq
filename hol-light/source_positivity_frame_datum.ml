(* Each extracted finite frame selects its actual persistent inductive
   datum, including its complete member group and index arities. *)
open Con_leche;;
open Source_positivity_frame_origin;;
open Source_positivity_node_frames;;
open Source_group_former_lookup;;
open Source_stored_group_selection;;
let SOURCE_POS_FRAME_DATUM = prove
 (`!S env cval blocks r ctx prog us ds grp ts.
   source_lfpFormerState S env cval blocks /\ source_ctxFind ctx=Env_find env /\
   source_posDeriv r env ctx(SourcePosFrame prog us ds grp)ts ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST grp) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`]SOURCE_POS_FRAME_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `cty:kexpr`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `us:klevel list`;`ds:kexpr list`;`n:kname`;`cty:kexpr`;`grp:(kname#kexpr)list`;
    `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`]SOURCE_NEST_GROWN_SEED_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`us:klevel list`;`ds:kexpr list`;`cty:kexpr`;
    `grp:(kname#kexpr)list`]SOURCE_STORED_GROUP_SELECTED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_NODE_DATUM = prove
 (`!S env cval blocks r ctx t.
   source_lfpFormerState S env cval blocks /\ source_ctxFind ctx=Env_find env /\
   source_posNodeFrame r env ctx t ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    MEM(source_keyName(source_posKey t))(source_lfpNames D) /\
    (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST(source_posGroup t)) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `r:source_calls`;`ctx:source_nest_ctx`;`source_posAnc t`;`source_keyLevels(source_posKey t)`;
    `source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`]SOURCE_POS_FRAME_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_positivity_frame_datum_theorems=[
 "SOURCE_POS_FRAME_DATUM",SOURCE_POS_FRAME_DATUM;
 "SOURCE_POS_NODE_DATUM",SOURCE_POS_NODE_DATUM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRAME DATUM VERIFIED] %s\n%!" name)source_positivity_frame_datum_theorems;;
