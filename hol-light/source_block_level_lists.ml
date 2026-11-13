(* Universe-parameter guards survive constructor grouping and the exact
   zip-based assembly used by source block recognition. *)
open Con_leche;;
open Source_block_parts;;
let SOURCE_ZIP_ALL = prove
 (`!xs:A list. !ys:B list. !P Q. ALL P xs /\ ALL Q ys ==>
   ALL(\q. P(FST q) /\ Q(SND q))(source_zip xs ys)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_ZIP;ALL] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ZIP;ALL;FST;SND] THEN ASM_MESON_TAC[]);;
let SOURCE_ALL_FILTER = prove
 (`!xs:A list. !P Q. ALL P xs ==> ALL P(FILTER Q xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER;ALL] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_GROUPS_ALL = prove
 (`!names lps np k cs P. ALL P cs ==> ALL(ALL P)(source_blockGroups names lps np k cs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_GROUPS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ALL;ALL_MAP] THEN DISCH_TAC THEN GEN_REWRITE_TAC I[GSYM ALL_MEM] THEN REWRITE_TAC[o_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL_FILTER THEN ASM_REWRITE_TAC[]);;
let SOURCE_MEMBER_ASSEMBLY_LEVELS = prove
 (`!cvs ns css lps. ALL(\cv. cv_lparams cv=lps)cvs /\
   ALL(ALL(\c:constant_val#num. cv_lparams(FST c)=lps))css ==>
   ALL(\ms. cv_lparams(source_ms_cvT ms)=lps /\
     ALL(\c:constant_val#num. cv_lparams(FST c)=lps)(source_ms_ctors ms))
    (MAP(\a. SourceMemberShape(FST(FST a))(SND(FST a))(SND a))(source_zip(source_zip cvs ns)css))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_MS_CVT;SOURCE_MS_CTORS] THEN
  MP_TAC(ISPECL[`cvs:constant_val list`;`ns:num list`;`\cv. cv_lparams cv=lps`;`\n:num. T`]SOURCE_ZIP_ALL) THEN
  ASM_REWRITE_TAC[ALL_T] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`source_zip(cvs:constant_val list)(ns:num list)`;`css:((constant_val#num)list)list`;
    `\q:constant_val#num. cv_lparams(FST q)=lps /\ T`;
    `ALL(\c:constant_val#num. cv_lparams(FST c)=lps)`]SOURCE_ZIP_ALL) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_MEMBER_ASSEMBLY_LPS = prove
 (`!cv cvs ns css rs np elim s large prop.
   LENGTH ns=LENGTH(CONS cv cvs) /\ LENGTH css=LENGTH(CONS cv cvs) ==>
   source_blockLps(SourceBlockShape
    (MAP(\a. SourceMemberShape(FST(FST a))(SND(FST a))(SND a))
      (source_zip(source_zip(CONS cv cvs)ns)css))rs np elim s large prop)=cv_lparams cv`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ns:num list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `css:((constant_val#num)list)list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SOURCE_ZIP;MAP;FST;SND;SOURCE_BLOCK_LPS;SOURCE_BS_MEMBERS;SOURCE_MS_CVT]);;
let source_block_level_lists_theorems=[
 "SOURCE_ZIP_ALL",SOURCE_ZIP_ALL;
 "SOURCE_ALL_FILTER",SOURCE_ALL_FILTER;
 "SOURCE_BLOCK_GROUPS_ALL",SOURCE_BLOCK_GROUPS_ALL;
 "SOURCE_MEMBER_ASSEMBLY_LEVELS",SOURCE_MEMBER_ASSEMBLY_LEVELS;
 "SOURCE_MEMBER_ASSEMBLY_LPS",SOURCE_MEMBER_ASSEMBLY_LPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK LEVEL LISTS VERIFIED] %s\n%!" name)source_block_level_lists_theorems;;
