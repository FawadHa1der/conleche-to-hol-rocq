(* A successfully expanded group selects its persistent datum and exact
   constructor row from the installed reading state. Seed lookup is recovered
   from the actual traversal, rather than supplied as an extra premise. *)
open Con_leche;;
open Source_group_former_lookup;;
open Source_group_stored_selection;;
open Source_stored_lfp_domain_state;;
let SOURCE_GROWN_STORED_CTOR_SELECTED = prove
 (`!S env cval blocks ctx hi us ds n ty grp np cs cv nf.
   source_lfpReadingState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_ctxFind ctx=Env_find env /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp /\
   source_nestGroupCtors ctx np(MAP FST grp)=INR cs /\ MEM(cv,nf)cs ==>
   ?D name j fs. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    (!k. MEM k(MAP FST grp) <=> MEM k(source_lfpNames D)) /\
    MEM name(MAP FST grp) /\
    source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
    source_lfpMember D name<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D(source_lfpMember D name))j=SOME(cv_name cv) /\
    source_nthOption(source_lfpFields D(source_lfpMember D name))j=SOME fs /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D(source_lfpMember D name)j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`ty:kexpr`;
    `grp:(kname#kexpr)list`;`np:num`;`cs:(constant_val#num)list`]SOURCE_NEST_GROWN_SEED_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`former:constant_val`;`caps:ind_caps`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `ty:kexpr`;`grp:(kname#kexpr)list`]SOURCE_STORED_GROUP_SELECTED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_READING_STATE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;
    `MAP FST(grp:(kname#kexpr)list)`;`np:num`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_GROUP_CTOR_SELECTED) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_READING_STATE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_SHAPE_COVERAGE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`name:kname`;`j:num`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_grown_stored_selection_theorems=[
 "SOURCE_GROWN_STORED_CTOR_SELECTED",SOURCE_GROWN_STORED_CTOR_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROWN STORED SELECTION VERIFIED] %s\n%!" name)source_grown_stored_selection_theorems;;
