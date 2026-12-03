(* Actual constructor checks supply the covered return targets used by the
   insertion fold; no native constructor-metadata completeness is assumed. *)
open Con_leche;;
open Source_ctor_fold_container_scope;;
open Source_ctor_container_scope;;
open Source_ctor_return_guards;;
open Source_constructor_indices;;
open Source_ctor_checked_signatures;;
open Source_ctor_installer_fresh;;
open Source_table_ctor_presence;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_accepted_operator_bounds;;
open Source_block_telescope;;
let SOURCE_CHECKED_CTOR_TARGETS_COVERED = prove
 (`!r support env p members css sorts blocks.
   source_checkBlockCtors r support env p members=INR(css,sorts) /\
   ALL(\q. ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=
     SOME(cv_name(source_ms_cvT(FST(q:source_member_shape#constant_val)))))members ==>
   ALL(ALL(\c. !n. ~(source_nestCtorEntry n(CICtor(FST c)(source_bs_nP p)(SND c))=NONE) ==>
    ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n))css`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`r:source_calls`;`support:kenv`;`env:kenv`;
    `p:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]
    SOURCE_BLOCK_CTORS_ROWS) THEN ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN
  X_GEN_TAC `q:source_member_shape#constant_val` THEN DISCH_TAC THEN
  X_GEN_TAC `c:constant_val#num` THEN DISCH_TAC THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_ctorReturnChecked support(cv_name(source_ms_cvT(FST(q:source_member_shape#constant_val))))(source_blockLps p)
    (source_bs_nP p)(source_ms_nIdx(FST(q:source_member_shape#constant_val)))(FST c)(SND c)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`r:source_calls`;`support:kenv`;`env:kenv`;
      `p:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]
      SOURCE_BLOCK_CTORS_RETURN_CHECKED) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `q:source_member_shape#constant_val`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:constant_val#num`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `n:kname=cv_name(source_ms_cvT(FST(q:source_member_shape#constant_val)))` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_CTOR_FOREIGN_ENTRY];ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_ACCEPTED_CTORS_EXPANSION_SCOPE = prove
 (`!r env p isRec out cvs p1 cr css sorts blocks D.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_posExpansionScope out blocks [] /\ MEM D blocks /\ source_lfpNames D=source_memberNames p1 ==>
   source_posExpansionScope(source_consBlockCtors(source_bs_nP p1)css out)blocks []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_CTORS_EXPANSION_SCOPE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
    REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CHECKED_CTOR_TARGETS_COVERED THEN
    MAP_EVERY EXISTS_TAC[`cr:source_calls`;`out:kenv`;`out:kenv`;
      `source_zip(source_bs_members p1)(cvs:constant_val list)`;`sorts:((klevel list)list)list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_ALL_ZIP_LEFT THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `ms:source_member_shape` THEN DISCH_TAC THEN
    EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `MEM(cv_name(source_ms_cvT ms))(source_memberNames p1)` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES] THEN ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL]]);;
let source_checked_ctor_container_scope_theorems=[
 "SOURCE_CHECKED_CTOR_TARGETS_COVERED",SOURCE_CHECKED_CTOR_TARGETS_COVERED;
 "SOURCE_ACCEPTED_CTORS_EXPANSION_SCOPE",SOURCE_ACCEPTED_CTORS_EXPANSION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CTOR CONTAINER SCOPE VERIFIED] %s\n%!" name)source_checked_ctor_container_scope_theorems;;
