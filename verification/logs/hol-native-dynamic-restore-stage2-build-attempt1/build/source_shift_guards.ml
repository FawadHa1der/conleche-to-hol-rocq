(* The exact scopeAllowed guard is invariant under injective annotated-leaf
   renaming, including the source's bound-variable and hereditary scope tests. *)
open Con_leche;;
open Source_major;;
open Source_depth_shift;;
open Source_shift_leaves;;
let SOURCE_DEPTH_LEAF_EXPR = prove
 (`!p l. EFVar(FST(source_depthLeaf p l))(SND(source_depthLeaf p l))=
   source_depthShift p(EFVar(FST l)(SND l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEPTH_LEAF;SOURCE_DEPTH_SHIFT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FST;SND]);;
let SOURCE_DEPTH_LEAF_INJECTIVE = prove
 (`!p a b. source_depthLeaf p a=source_depthLeaf p b <=> a=b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `\l:num#kexpr. EFVar(FST l)(SND l)`) THEN
    REWRITE_TAC[SOURCE_DEPTH_LEAF_EXPR;SOURCE_DEPTH_SHIFT_INJECTIVE;injectivity "kexpr"] THEN MESON_TAC[PAIR];
    SIMP_TAC[]]);;
let SOURCE_DEPTH_LEAF_MEM = prove
 (`!p l xs. MEM(source_depthLeaf p l)(MAP(source_depthLeaf p)xs) <=> MEM l xs`,
  REWRITE_TAC[MEM_MAP] THEN MESON_TAC[SOURCE_DEPTH_LEAF_INJECTIVE]);;
let SOURCE_DEPTH_SCOPE_ALLOWED = prove
 (`!d p fab major. p<=d /\ source_wscoped d fab /\ source_wscoped d major ==>
   (source_scopeAllowed(SUC d)(source_depthShift p fab)(source_depthShift p major) <=>
    source_scopeAllowed d fab major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarLeaves(source_depthShift p fab)=MAP(source_depthLeaf p)(source_fvarLeaves fab) /\
   source_fvarLeaves(source_depthShift p major)=MAP(source_depthLeaf p)(source_fvarLeaves major)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEPTH_SHIFT_LEAVES];ALL_TAC] THEN REWRITE_TAC[SOURCE_SCOPE_ALLOWED] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SCOPED;SOURCE_DEPTH_SHIFT_BOUND;SOURCE_DEPTH_SHIFT_LEAVES;
   ALL_MAP;SOURCE_DEPTH_LEAF_MEM;o_DEF]);;
let source_shift_guards_theorems = [
 "SOURCE_DEPTH_LEAF_EXPR",SOURCE_DEPTH_LEAF_EXPR;
 "SOURCE_DEPTH_LEAF_INJECTIVE",SOURCE_DEPTH_LEAF_INJECTIVE;
 "SOURCE_DEPTH_LEAF_MEM",SOURCE_DEPTH_LEAF_MEM;
 "SOURCE_DEPTH_SCOPE_ALLOWED",SOURCE_DEPTH_SCOPE_ALLOWED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT GUARDS VERIFIED] %s\n%!" name)source_shift_guards_theorems;;
