(* Exact annotation-leaf transport under source shifting. The unshifted
   variable branch keeps its annotation verbatim, as pinned upstream does. *)
open Con_leche;;
open Source_syntax;;
open Source_defeq_body;;
open Source_depth_shift;;
let SOURCE_DEPTH_LEAF = new_definition
 `source_depthLeaf p(l:num#kexpr)=if p<=FST l then(SUC(FST l),source_depthShift p(SND l))else l`;;
let SOURCE_DEPTH_LEAF_SELF = prove
 (`!p i ty. i<p ==> source_depthLeaf p(i,ty)=(i,ty)`,
  SIMP_TAC[SOURCE_DEPTH_LEAF;FST;SND;GSYM NOT_LE]);;
let SOURCE_DEPTH_LEAVES_SELF = prove
 (`!e p. source_wscoped p e ==> MAP(source_depthLeaf p)(source_fvarLeaves e)=source_fvarLeaves e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ_DEGEN THEN
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM] THEN ASM_MESON_TAC[SOURCE_DEPTH_LEAF_SELF;SOURCE_LEAF_SCOPED]);;
let SOURCE_DEPTH_SHIFT_LEAVES = prove
 (`!e p d. source_wscoped d e ==>
   source_fvarLeaves(source_depthShift p e)=MAP(source_depthLeaf p)(source_fvarLeaves e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WSCOPED;SOURCE_FVARLEAVES;MAP;MAP_APPEND] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FVARLEAVES;SOURCE_DEPTH_LEAF;FST;SND] THEN AP_TERM_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `a0:num` THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_DEPTH_LEAVES_SELF THEN
      MATCH_MP_TAC SOURCE_WSCOPED_MONO THEN EXISTS_TAC `a0:num` THEN ASM_MESON_TAC[NOT_LE;LT_IMP_LE]]) THEN ASM_MESON_TAC[]);;
let SOURCE_DEPTH_SHIFT_LEVELS = prove
 (`!e p ks us. source_depthShift p(source_instantiateLevels ks us e)=
   source_instantiateLevels ks us(source_depthShift p e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INSTANTIATELEVELS] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_HAS_FVAR = prove
 (`!e p. source_hasFvar(source_depthShift p e) <=> source_hasFvar e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_HAS_FVAR_CLAUSES] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_CLOSED = prove
 (`!e p. ~source_hasFvar e ==> source_depthShift p e=e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HAS_FVAR] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN ASM_REWRITE_TAC[LE_0]);;
let source_shift_leaves_theorems = [
 "SOURCE_DEPTH_LEAF_SELF",SOURCE_DEPTH_LEAF_SELF;
 "SOURCE_DEPTH_LEAVES_SELF",SOURCE_DEPTH_LEAVES_SELF;
 "SOURCE_DEPTH_SHIFT_LEAVES",SOURCE_DEPTH_SHIFT_LEAVES;
 "SOURCE_DEPTH_SHIFT_LEVELS",SOURCE_DEPTH_SHIFT_LEVELS;
 "SOURCE_DEPTH_SHIFT_HAS_FVAR",SOURCE_DEPTH_SHIFT_HAS_FVAR;
 "SOURCE_DEPTH_SHIFT_CLOSED",SOURCE_DEPTH_SHIFT_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT LEAVES VERIFIED] %s\n%!" name)source_shift_leaves_theorems;;
