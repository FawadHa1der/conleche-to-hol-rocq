(* A successful mutual-container expansion selects one existing stored
   datum.  The executed group has exactly that datum's member names; its
   arities come from the retained raw former telescope, not from a caller
   supplied semantic equation.  Selection does not require unique names. *)
open Con_leche;;
open Source_nest_frames;;
open Source_stored_lfp_state;;
let SOURCE_LFP_MEMBER = new_definition
 `source_lfpMember D n = @m. source_nthOption(source_lfpNames D)m=SOME n`;;
let SOURCE_LFP_MEMBER_SELECTED = prove
 (`!D n. MEM n(source_lfpNames D) ==>
   source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
   source_lfpMember D n<source_lfpMembers D`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?m. source_nthOption(source_lfpNames D)m=SOME n` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_MEMBER] THEN CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_LFP_MEMBERS] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN]]);;
let SOURCE_LFP_MEMBER_ARITY = prove
 (`!D env ctx n. source_lfpFormerSyntax D env /\ source_ctxFind ctx=Env_find env /\
   MEM n(source_lfpNames D) ==>
   source_nestArity ctx n=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpFormerSyntax D env` THEN REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX] THEN
  DISCH_THEN(MP_TAC o SPECL[`source_lfpMember D n`;`n:kname`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` MP_TAC)) THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_NEST_ARITY;ASSUME `source_ctxFind ctx=Env_find env`;
    ASSUME `Env_find env n=SOME(CIIndAll cv caps)`] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
    [GSYM(ASSUME `source_mkPis(source_lfpOwnParams D(source_lfpMember D n))
      (source_mkPis(source_lfpIndices D(source_lfpMember D n))(ESort(source_formerSort cv)))=cv_type cv`)] THEN
  REWRITE_TAC[GSYM SOURCE_MK_PIS_APPEND;SOURCE_PI_BINDERS_MK_SORT;FST;LENGTH_APPEND] THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_GROW_GROUP_NAMES = prove
 (`!names ctx hi us ds grp out. source_nestGrowGroup ctx hi us ds names grp=INR out ==>
   MAP FST out=APPEND(MAP FST grp)names`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum";APPEND_NIL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num#kexpr` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(q:num#kexpr))]`;`out:(kname#kexpr)list`]) THEN
  ASM_REWRITE_TAC[MAP_APPEND;MAP;FST;GSYM APPEND_ASSOC;APPEND]);;
let SOURCE_STORED_GROUP_SELECTED = prove
 (`!S env cval blocks ctx n cv caps hi us ds ty grp.
   source_lfpFormerState S env cval blocks /\ source_ctxFind ctx=Env_find env /\
   Env_find env n=SOME(CIIndAll cv caps) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    caps_all caps=source_lfpNames D /\ caps_nparams caps=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST grp) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+
       LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_LFP_FORMER_STATE_FIND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `D:source_lfp_datum` THEN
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
let source_stored_group_selection_theorems=[
 "SOURCE_LFP_MEMBER_SELECTED",SOURCE_LFP_MEMBER_SELECTED;
 "SOURCE_LFP_MEMBER_ARITY",SOURCE_LFP_MEMBER_ARITY;
 "SOURCE_NEST_GROW_GROUP_NAMES",SOURCE_NEST_GROW_GROUP_NAMES;
 "SOURCE_STORED_GROUP_SELECTED",SOURCE_STORED_GROUP_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP SELECTION VERIFIED] %s\n%!" name)source_stored_group_selection_theorems;;
