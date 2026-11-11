(* Hereditary annotation closure and source frames under the exact depth shift. *)
open Con_leche;;
open Source_syntax;;
open Source_depth_shift;;
let SOURCE_ANNOTATIONS = new_recursive_definition expr_RECURSION
 `(!i. source_annotations(EBVar i) <=> T) /\
  (!i ty. source_annotations(EFVar i ty) <=> source_bvarBound ty=0 /\ source_annotations ty) /\
  (!u. source_annotations(ESort u) <=> T) /\ (!n us. source_annotations(EConst n us) <=> T) /\
  (!a b. source_annotations(EApp a b) <=> source_annotations a /\ source_annotations b) /\
  (!a b. source_annotations(ELam a b) <=> source_annotations a /\ source_annotations b) /\
  (!a b. source_annotations(EForall a b) <=> source_annotations a /\ source_annotations b) /\
  (!a b c. source_annotations(ELet a b c) <=> source_annotations a /\ source_annotations b /\ source_annotations c) /\
  (!l. source_annotations(ELit l) <=> T) /\ (!n i e. source_annotations(EProj n i e) <=> source_annotations e)`;;
let SOURCE_ANNOTATIONS_LEAVES = prove
 (`!e. source_annotations e <=> source_leavesBounded e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ANNOTATIONS;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM;MEM_APPEND;PAIR_EQ] THEN
  MESON_TAC[]);;
let SOURCE_DEPTH_SHIFT_ANNOTATIONS = prove
 (`!e p. source_annotations(source_depthShift p e) <=> source_annotations e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_ANNOTATIONS] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_ANNOTATIONS;SOURCE_DEPTH_SHIFT_BOUND]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_SHIFT_FRAME = prove
 (`!e p d. p<=d ==> (source_frame(SUC d)(source_depthShift p e) <=> source_frame d e)`,
  SIMP_TAC[SOURCE_FRAME;SOURCE_DEPTH_SHIFT_BOUND;GSYM SOURCE_ANNOTATIONS_LEAVES;
    SOURCE_DEPTH_SHIFT_ANNOTATIONS;SOURCE_DEPTH_SHIFT_SCOPED]);;
let source_depth_frames_theorems = [
 "SOURCE_ANNOTATIONS_LEAVES",SOURCE_ANNOTATIONS_LEAVES;
 "SOURCE_DEPTH_SHIFT_ANNOTATIONS",SOURCE_DEPTH_SHIFT_ANNOTATIONS;
 "SOURCE_DEPTH_SHIFT_FRAME",SOURCE_DEPTH_SHIFT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE DEPTH FRAMES VERIFIED] %s\n%!" name)source_depth_frames_theorems;;
