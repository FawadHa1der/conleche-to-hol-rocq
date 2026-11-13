(* A finite, executable lookup table for the exact constructor values.
   Entries keep member and constructor positions and the recorded normalized
   crest. Defaults are used only outside the stored list bounds. *)
open Con_leche;;
open Source_block_shape;;
open Source_recorded_row_exact;;
let SOURCE_RECORDED_CTOR_ENTRIES = new_definition
 `source_recordedCtorEntries p(outs:((source_nest_kind list#kexpr)list)list)=
   source_flat(list_of_seq(\m. list_of_seq(\j.
    let c=EL j(source_ms_ctors(source_blockMemberAt p m)) in
    (FST c,m,j,SND c,SND(source_getDefault(source_getDefault outs m[])j([],EBVar 0))))
     (LENGTH(source_ms_ctors(source_blockMemberAt p m))))(LENGTH(source_bs_members p)))`;;
let SOURCE_SEQ_MEMBER = prove
 (`!f:num->A. !n y. MEM y(list_of_seq f n) <=> ?i. i<n /\ y=f i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL;LENGTH_LIST_OF_SEQ] THEN MESON_TAC[EL_LIST_OF_SEQ]);;
let SOURCE_FLAT_MEMBER = prove
 (`!xss:(A list)list. !x. MEM x(source_flat xss) <=> ?xs. MEM xs xss /\ MEM x xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FLAT;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let SOURCE_FLAT_SEQ_MEMBER = prove
 (`!f:num->A list. !n y. MEM y(source_flat(list_of_seq f n)) <=> ?i. i<n /\ MEM y(f i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FLAT_MEMBER;SOURCE_SEQ_MEMBER] THEN MESON_TAC[]);;
let SOURCE_CTOR_ENTRIES_MEMBER = prove
 (`!p outs cv m j nf closed. MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) <=>
   m<LENGTH(source_bs_members p) /\ j<LENGTH(source_ms_ctors(source_blockMemberAt p m)) /\
   cv=FST(EL j(source_ms_ctors(source_blockMemberAt p m))) /\
   nf=SND(EL j(source_ms_ctors(source_blockMemberAt p m))) /\
   closed=SND(source_getDefault(source_getDefault outs m[])j([],EBVar 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RECORDED_CTOR_ENTRIES;SOURCE_FLAT_SEQ_MEMBER;SOURCE_SEQ_MEMBER;
    LET_DEF;LET_END_DEF;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_CTOR_ENTRY_RAW = prove
 (`!p outs cv m j nf closed. MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) ==>
   m<LENGTH(source_bs_members p) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   closed=SND(source_getDefault(source_getDefault outs m[])j([],EBVar 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_ENTRIES_MEMBER;SOURCE_NTH_OPTION_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIR]);;
let SOURCE_CTOR_ENTRIES_COVER = prove
 (`!p outs cv nf. MEM(cv,nf)(source_allCtors p) ==>
   ?m j closed. MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS;SOURCE_FLAT_MEMBER;MEM_MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:(constant_val#num)list`(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC)ASSUME_TAC)) THEN
  SUBGOAL_THEN `?m. m<LENGTH(source_bs_members p) /\ ms=EL m(source_bs_members p)`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_blockMemberAt p m=ms` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT];ALL_TAC] THEN
  SUBGOAL_THEN `?j. j<LENGTH(source_ms_ctors ms) /\ (cv,nf)=EL j(source_ms_ctors ms)`
   (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`m:num`;`j:num`;`SND(source_getDefault(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])j([],EBVar 0))`] THEN
  ASM_REWRITE_TAC[SOURCE_CTOR_ENTRIES_MEMBER] THEN ASM_MESON_TAC[FST;SND]);;
let SOURCE_FIND_EXISTS = prove
 (`!xs:A list. !P. (?x. MEM x xs /\ P x) ==> ?x. source_find P xs=SOME x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_FIND] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_ctor_entry_records_theorems=[
 "SOURCE_SEQ_MEMBER",SOURCE_SEQ_MEMBER;
 "SOURCE_FLAT_MEMBER",SOURCE_FLAT_MEMBER;
 "SOURCE_FLAT_SEQ_MEMBER",SOURCE_FLAT_SEQ_MEMBER;
 "SOURCE_CTOR_ENTRIES_MEMBER",SOURCE_CTOR_ENTRIES_MEMBER;
 "SOURCE_CTOR_ENTRY_RAW",SOURCE_CTOR_ENTRY_RAW;
 "SOURCE_CTOR_ENTRIES_COVER",SOURCE_CTOR_ENTRIES_COVER;
 "SOURCE_FIND_EXISTS",SOURCE_FIND_EXISTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ENTRY RECORDS VERIFIED] %s\n%!" name)source_ctor_entry_records_theorems;;
