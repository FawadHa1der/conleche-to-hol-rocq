(* The source's whole-block constructor uniqueness and common declaration
   checks supply precisely the freshness required by the installation fold. *)
open Con_leche;;
open Source_ctor_checked_signatures;;
let SOURCE_BLOCK_SORT_CTORS = prove
 (`!p s. source_allCtors(source_blockWithSort p s)=source_allCtors p`,
  REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS;SOURCE_BLOCK_SORT_FIELDS]);;
let SOURCE_ACCEPTED_CTOR_LIST_FRESH = prove
 (`!r env p isRec out cvs p1 cr css sorts.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   source_formersFresh out(MAP FST(source_allCtors p1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_allCtors p1=source_allCtors p /\ css=MAP source_ms_ctors(source_bs_members p1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS;SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FORMERS_FRESH] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM MAP_o;o_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. source_checkConstantVal cr out cv=INR T)(MAP FST(source_allCtors p1))` MP_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`cr:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
     `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`]SOURCE_CHECKED_CTOR_SIGNATURES) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]]);;
let source_ctor_installer_fresh_theorems=[
 "SOURCE_BLOCK_SORT_CTORS",SOURCE_BLOCK_SORT_CTORS;
 "SOURCE_ACCEPTED_CTOR_LIST_FRESH",SOURCE_ACCEPTED_CTOR_LIST_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR INSTALLER FRESH VERIFIED] %s\n%!" name)source_ctor_installer_fresh_theorems;;
