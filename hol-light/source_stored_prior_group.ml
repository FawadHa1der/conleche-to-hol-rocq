(* A grown group is identified from one already selected prior record;
   no cover for the current block's newly installed formers is required. *)
open Con_leche;;
open Source_stored_group_selection;;
open Source_stored_prior_records;;
let SOURCE_LFP_LOCAL_GROUP_SELECTED = prove
 (`!S D env cval ctx n cv caps hi us ds ty grp m.
   source_lfpFormerRecord S D env cval /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_ctxFind ctx=Env_find env /\
   Env_find env n=SOME(CIIndAll cv caps) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   caps_all caps=source_lfpNames D /\ caps_nparams caps=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST grp) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+
       LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env m n cv caps` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `caps_all caps=source_lfpNames D /\ caps_nparams caps=LENGTH(source_lfpParams D) /\ source_lfpFormerSyntax D env /\
    source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `MEM n(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `MAP FST(grp:(kname#kexpr)list)=CONS n(source_nestFrameMates ctx n)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;
      `ds:kexpr list`;`[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ASM_REWRITE_TAC[MAP;FST;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `!name. MEM name(MAP FST(grp:(kname#kexpr)list)) <=> MEM name(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM;SOURCE_NEST_FRAME_MATES_OTHER;SOURCE_NEST_BLOCK_OF] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_MEMBER_ARITY]);;
let SOURCE_LFP_PRIOR_GROUP_SELECTED = prove
 (`!S prior env cval blocks ctx n cv caps hi us ds ty grp.
   source_lfpStoredRecords S env cval blocks /\ source_lfpFormerCover prior blocks /\
   source_lookupGrowth prior env /\ source_resolved prior n /\ source_ctxFind ctx=Env_find env /\
   Env_find env n=SOME(CIIndAll cv caps) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
    source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D /\
    caps_all caps=source_lfpNames D /\ caps_nparams caps=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST grp) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`prior:kenv`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_LFP_PRIOR_RECORD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ty:kexpr`;
    `grp:(kname#kexpr)list`;`m:num`]SOURCE_LFP_LOCAL_GROUP_SELECTED) THEN ASM_REWRITE_TAC[]);;
let source_stored_prior_group_theorems=[
 "SOURCE_LFP_LOCAL_GROUP_SELECTED",SOURCE_LFP_LOCAL_GROUP_SELECTED;
 "SOURCE_LFP_PRIOR_GROUP_SELECTED",SOURCE_LFP_PRIOR_GROUP_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PRIOR GROUP VERIFIED] %s\n%!" name)source_stored_prior_group_theorems;;
