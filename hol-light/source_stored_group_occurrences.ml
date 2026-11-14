(* The semantic group occurrence predicate is the exact source predicate
   after its executed reversed-hole extension.  Member arities are derived
   from the stored raw telescope, without dropping parameter positions. *)
open Con_leche;;
open Source_recursive_group_occurrences;;
open Source_stored_group_relation;;
let SOURCE_GROUP_NEWS = new_definition
 `source_groupNews us ds hi grp = MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp`;;
let SOURCE_GROUP_NEWS_LENGTH = prove
 (`!us ds hi grp. LENGTH(source_groupNews us ds hi grp)=LENGTH grp`,
  REWRITE_TAC[SOURCE_GROUP_NEWS;LENGTH_MAP]);;
let SOURCE_GROUP_NEWS_NTH = prove
 (`!us ds hi grp j h. source_nthOption(source_groupNews us ds hi grp)j=SOME h <=>
   ?p. source_nthOption grp j=SOME p /\ h=SourceNestHole(SourceNestKey(FST p)us ds)hi`,
  REWRITE_TAC[SOURCE_GROUP_NEWS;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let SOURCE_LFP_GROUP_OCCURRENCE_SOURCE = prove
 (`!D env ctx prog us ds grp i arity. source_lfpFormerSyntax D env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) ==>
   (source_closedOccurrence ctx
      (APPEND(REVERSE(source_groupNews us ds(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))grp))prog)
      (source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH grp)i arity <=>
    source_lfpGroupOccurrence D grp(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))i arity)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j p:kname#kexpr. source_nthOption grp j=SOME p ==>
    source_nestArity ctx(FST p)=LENGTH(ds:kexpr list)+LENGTH(source_lfpIndices D(source_lfpMember D(FST p)))` (LABEL_TAC "arities") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_MEMBER_ARITY THEN
    EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
     [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `p:kname#kexpr` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ASM_MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `source_groupNews us ds(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))grp`;`i:num`;`arity:num`]SOURCE_GROUP_OCCURRENCE) THEN
  REWRITE_TAC[SOURCE_GROUP_NEWS_LENGTH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_LFP_GROUP_OCCURRENCE;SOURCE_GROUP_NEWS_NTH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`j:num`;`p:kname#kexpr`] THEN
    ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME] THEN
    UNDISCH_TAC `arity+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))` THEN
    REWRITE_TAC[ASSUME `h=SourceNestHole(SourceNestKey(FST(p:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`;SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME] THEN
    USE_THEN "arities"(fun th->REWRITE_TAC[MATCH_MP(SPECL[`j:num`;`p:kname#kexpr`]th)(ASSUME `source_nthOption(grp:(kname#kexpr)list)j=SOME p`)]) THEN
    MESON_TAC[EQ_ADD_RCANCEL;ADD_SYM];
    DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`j:num`;`SourceNestHole(SourceNestKey(FST(p:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`] THEN
    ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME] THEN CONJ_TAC THENL
     [EXISTS_TAC `p:kname#kexpr` THEN ASM_REWRITE_TAC[];
      USE_THEN "arities"(fun th->REWRITE_TAC[MATCH_MP(SPECL[`j:num`;`p:kname#kexpr`]th)(ASSUME `source_nthOption(grp:(kname#kexpr)list)j=SOME p`)]) THEN ASM_REWRITE_TAC[ADD_SYM]]]);;
let source_stored_group_occurrences_theorems=[
 "SOURCE_GROUP_NEWS_LENGTH",SOURCE_GROUP_NEWS_LENGTH;
 "SOURCE_GROUP_NEWS_NTH",SOURCE_GROUP_NEWS_NTH;
 "SOURCE_LFP_GROUP_OCCURRENCE_SOURCE",SOURCE_LFP_GROUP_OCCURRENCE_SOURCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP OCCURRENCES VERIFIED] %s\n%!" name)source_stored_group_occurrences_theorems;;
