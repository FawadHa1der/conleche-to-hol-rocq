(* Exact source annotations derive semantic leaf grading from the actual
   satisfying context. No independent leaf-typing capability is assumed. *)
open Con_leche;;
open Source_syntax;;
open Graded_context;;
open Source_context;;
open Source_iota_fit;;
open Source_semantic_services;;
open Source_type_context;;
open Source_field_sort_semantics;;
let SOURCE_EXACT_BINDINGS = new_definition
 `source_exactBindings d Gamma e <=> !i ty. MEM(i,ty)(source_fvarLeaves e) ==>
   ctx_lookup Gamma(d-1-i)=SOME(source_readAt i ty)`;;
let SOURCE_LEAF_READING_SHIFT = prove
 (`!d e i ty. source_frame d e /\ MEM(i,ty)(source_fvarLeaves e) ==>
   source_readAt d ty=liftN(SUC(d-1-i))0(source_readAt i ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<d /\ source_wscoped i ty /\ source_bvarBound ty=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_LEAF_SCOPED;SOURCE_LEAVES_BOUNDED];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN
  MP_TAC(ISPECL[`ty:kexpr`;`i:num`;`SUC(d-1-i)`;`0`] SOURCE_CLOSE_ADD) THEN
  SUBGOAL_THEN `i+SUC(d-1-i)=d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OFFSET_SPLIT];ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_WSCOPED_RANGE]);;
let SOURCE_EXACT_BINDINGS_LEAVES = prove
 (`!S cval env phi d Gamma e rho. source_frame d e /\ source_exactBindings d Gamma e /\
   GSat S cval env Gamma phi rho ==> source_leavesGr S cval env phi d e rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LEAVESGR] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_readAt d ty=liftN(SUC(d-1-i))0(source_readAt i ty)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAF_READING_SHIFT THEN EXISTS_TAC `e:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GRADEDTY;GRADED_LIFTN;INTERP_LIFTN] THEN
  MP_TAC(SPECL[`Gamma:kexpr list`;`d-1-i`;`source_readAt i ty`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`] GSAT_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_EXACT_BINDINGS]);;
let SOURCE_EXACT_BINDINGS_CONTEXT = prove
 (`!S cval env phi d Gamma e. LENGTH Gamma=d /\ source_frame d e /\ source_exactBindings d Gamma e ==>
   source_ctxOk S cval env phi d Gamma e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CTXOK] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_FROM_LOOKUP THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_EXACT_BINDINGS];
    ASM_MESON_TAC[SOURCE_EXACT_BINDINGS_LEAVES]]);;
let SOURCE_EXACT_CHECKED_TYPE = prove
 (`!S cval env phi r d Gamma e ty u rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH Gamma=d /\ source_frame d e /\
   source_exactBindings d Gamma e /\ GSat S cval env Gamma phi rho /\
   source_call_infer r env d e=INR ty /\ source_ensureSort r env d ty=INR u ==>
   source_framedTypeAt S cval env phi rho d e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho e` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_IOTA_GOOD] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_EXACT_BINDINGS_CONTEXT;SOURCE_CTXOK];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `d:num`;`e:kexpr`;`ty:kexpr`;`u:klevel`;`Gamma:kexpr list`;`rho:num->V`] SOURCE_CHECKED_FIELD_UNIVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN
  EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let source_binding_context_theorems = [
 "SOURCE_LEAF_READING_SHIFT",SOURCE_LEAF_READING_SHIFT;
 "SOURCE_EXACT_BINDINGS_LEAVES",SOURCE_EXACT_BINDINGS_LEAVES;
 "SOURCE_EXACT_BINDINGS_CONTEXT",SOURCE_EXACT_BINDINGS_CONTEXT;
 "SOURCE_EXACT_CHECKED_TYPE",SOURCE_EXACT_CHECKED_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BINDING CONTEXT VERIFIED] %s\n%!" name)source_binding_context_theorems;;
