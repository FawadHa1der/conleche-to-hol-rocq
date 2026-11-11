(* Concrete block context geometry and constructor frames, derived from
   the actual context-building operation rather than supplied metadata. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_records;;
open Source_nest_context;;
open Source_bound_variables;;
open Source_hole_bindings;;
open Source_block_bindings;;
open Source_crest_bindings;;
let SOURCE_BLOCK_CONTEXT_GEOMETRY = prove
 (`!p cvs find ctx hs. source_blockNestCtx p cvs find=INR(ctx,hs) ==>
   LENGTH hs=LENGTH(source_ctxNames ctx) /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   LENGTH(APPEND(source_ctxParams ctx)hs)=source_hiAt ctx 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(hs:kexpr list)=LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CTXPARAMS;SOURCE_CTXNUMPARAMS] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_HI_AT;ADD_CLAUSES]);;
let SOURCE_BLOCK_CREST_FRAME = prove
 (`!p cvs find ctx hs cty crest.
   (!cv. MEM cv cvs ==> source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0) /\
   (!n cv caps. find n=SOME(CIIndAll cv caps) ==> source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0) /\
   source_blockNestCtx p cvs find=INR(ctx,hs) /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs cty=SOME crest ==>
   source_frame(source_hiAt ctx 0)crest /\ source_knownVariables(APPEND(source_ctxParams ctx)hs)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)hs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`ctx:source_nest_ctx`;`hs:kexpr list`]
    SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`hs:kexpr list`;`cty:kexpr`;`crest:kexpr`]
      SOURCE_CREST_FRAME) THEN ASM_REWRITE_TAC[LE_0] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`hs:kexpr list`;`cty:kexpr`;`crest:kexpr`;
      `APPEND(source_ctxParams ctx)hs`] SOURCE_CREST_KNOWN) THEN ASM_REWRITE_TAC[LE_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF]]);;
let source_block_crest_theorems = [
 "SOURCE_BLOCK_CONTEXT_GEOMETRY",SOURCE_BLOCK_CONTEXT_GEOMETRY;
 "SOURCE_BLOCK_CREST_FRAME",SOURCE_BLOCK_CREST_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK CREST VERIFIED] %s\n%!" name)source_block_crest_theorems;;
