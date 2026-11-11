(* Properties of the actual uniform positivity classifier. A container walk
   always returns Nested, and abstraction cannot create an inductive
   occurrence. These facts distinguish ordinary fields from recursive ones. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_frames;;
open Source_nest_walk;;
let SOURCE_ABSTRACT_NO_OCCURRENCE = prove
 (`!e names lo hi d k. ~source_nestOcc names lo hi e ==>
   ~source_nestOcc names lo hi(source_abstract1 d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC];
    DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT1] THEN COND_CASES_TAC THEN REWRITE_TAC[SOURCE_NEST_OCC];
    REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC];
    REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC;DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC;DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC;DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC;DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC];
    DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_NEST_OCC] THEN ASM_SIMP_TAC[]]);;
let SOURCE_NEST_NEW_KIND = prove
 (`!ctx r env rec prog kb n us ds np cty st kind st'.
   source_nestContNew ctx r env rec prog kb n us ds np cty st=INR(kind,st') ==>
   kind=SourceNested(~(kb=0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;
    injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_KEY_KIND = prove
 (`!ctx r env rec prog kb n us ds np cty st kind st'.
   source_nestContKey ctx r env rec prog kb n us ds np cty st=INR(kind,st') ==>
   kind=SourceNested(~(kb=0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_NEST_NEW_KIND]);;
let SOURCE_NEST_CONTAINER_KIND = prove
 (`!ctx r env rec prog kb n us args st kind st'.
   source_nestCont ctx r env rec prog kb n us args st=INR(kind,st') ==>
   kind=SourceNested(~(kb=0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_NEST_KEY_KIND]);;
let source_ordinary_positivity_theorems = [
 "SOURCE_ABSTRACT_NO_OCCURRENCE",SOURCE_ABSTRACT_NO_OCCURRENCE;
 "SOURCE_NEST_NEW_KIND",SOURCE_NEST_NEW_KIND;
 "SOURCE_NEST_KEY_KIND",SOURCE_NEST_KEY_KIND;
 "SOURCE_NEST_CONTAINER_KIND",SOURCE_NEST_CONTAINER_KIND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY POSITIVITY VERIFIED] %s\n%!" name)source_ordinary_positivity_theorems;;
