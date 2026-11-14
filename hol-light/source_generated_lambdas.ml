(* Exact reading of the source-generated lambda telescope. The resulting
   fields and body use the same environments as the constructor carrier. *)
open Con_leche;;
open Source_telescope_read;;
open Source_rec_rulecheck;;
let SOURCE_FRAME_LAM_PI = prove
 (`!d A b. source_frame d(ELam A b) <=> source_frame d(EForall A b)`,
  REWRITE_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES]);;
let SOURCE_CLOSE_LAMS_FRAME = prove
 (`!fs d body. source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body ==>
   source_frame d(source_closeLams fs d body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;SOURCE_CLOSE_LAMS;LENGTH;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FRAME_LAM_PI] THEN
  MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_READ_ABSTRACT_LAM = prove
 (`!d A body. source_fvarRange body<=SUC d ==>
   source_readAt d(ELam A(source_abstract1 d 0 body))=
    ELam(source_readAt d A)(source_readAt(SUC d)body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLOSE_ABSTRACT]);;
let SOURCE_READ_CLOSE_LAMS = prove
 (`!fs d body. source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body ==>
   source_readAt d(source_closeLams fs d body)=
    source_mkLams(source_readFields d fs)(source_readAt(d+LENGTH fs)body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLOSE_LAMS;SOURCE_READ_FIELDS;SOURCE_MK_LAMS;LENGTH;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_closeLams(t:kexpr list)(SUC d)body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_LAMS_FRAME THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_closeLams(t:kexpr list)(SUC d)body)<=SUC d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_ABSTRACT_LAM] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`body:kexpr`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let source_generated_lambdas_theorems=[
 "SOURCE_FRAME_LAM_PI",SOURCE_FRAME_LAM_PI;
 "SOURCE_CLOSE_LAMS_FRAME",SOURCE_CLOSE_LAMS_FRAME;
 "SOURCE_READ_ABSTRACT_LAM",SOURCE_READ_ABSTRACT_LAM;
 "SOURCE_READ_CLOSE_LAMS",SOURCE_READ_CLOSE_LAMS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED LAMBDAS VERIFIED] %s\n%!" name)source_generated_lambdas_theorems;;
