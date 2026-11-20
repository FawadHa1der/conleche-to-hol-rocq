(* The executed container index no-occurrence guard supplies the exact
   constant index readings needed by carrier-support transport. *)
open Con_leche;;
open Source_nested_telescope_context;;
open Source_type_context;;
open Source_ordinary_ctor;;
open Source_hole_closing;;
let SOURCE_NESTED_INDEX_GUARD_CONSTANT = prove
 (`!S cval env phi rel d ctx hi n us ds indices.
   source_nestedTypedOn S cval env phi rel d(mkAppN(EConst n us)(APPEND ds indices)) /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)hi) /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)indices ==>
   ALL(source_constOn S cval env phi rel)(MAP(source_readAt d)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM;SOURCE_CONST_ON] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d(mkAppN(EConst n us)(APPEND ds indices))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d a /\ ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;ALL_APPEND;ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`a:kexpr`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`hi:num`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rel:(num->V)->(num->V)->bool`]SOURCE_READ_CONSTANT_OFF_HOLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];
    REWRITE_TAC[SOURCE_CONST_ON] THEN ASM_MESON_TAC[]]);;
let source_stored_key_guards_theorems=["SOURCE_NESTED_INDEX_GUARD_CONSTANT",SOURCE_NESTED_INDEX_GUARD_CONSTANT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY GUARDS VERIFIED] %s\n%!" name)source_stored_key_guards_theorems;;
