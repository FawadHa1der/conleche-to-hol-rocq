(* Actual accepted former names use the concrete recorded family. The source
   metadata and checked parameter arity derive its unitlike value law. *)
open Con_leche;;
open Source_recorded_unitlike_shape;;
let SOURCE_RECORDED_NAMED_UNITLIKE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws cs outs m cv.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME cv /\
   caps_unitlike(source_blockCapsAt p1 m isRec) /\ cs m=source_ms_ctors(source_blockMemberAt p1 m) /\
   (!j. j<LENGTH(source_ctxNames ctx) ==>
    ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
      (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)))(cs j)(outs j)) ==>
   !phi args x y. LENGTH args=caps_unitParams(source_blockCapsAt p1 m isRec) /\
   st_IsTy S(spine_apps S(source_namedFormer S cval env ctx cv iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m phi)args) /\
   st_mem S x(spine_apps S(source_namedFormer S cval env ctx cv iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m phi)args) /\
   st_mem S y(spine_apps S(source_namedFormer S cval env ctx cv iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m phi)args) ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\
    LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=caps_unitParams(source_blockCapsAt p1 m isRec)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_UNITLIKE_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `?ctor q. (cs:num->(constant_val#num)list)m=[ctor,0] /\ (outs:num->(source_nest_kind list#kexpr)list)m=[q]`
    (X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_RECORDED_UNITLIKE_ROW THEN MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`isRec:bool`;
     `source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)`;`source_ctxNumParams ctx`;`source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAMED_FORMER;SOURCE_CHECKED_FORMER_VALUE] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_NULLARY_CURRIED THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`\i:num. st_empty S`;
    `source_formerParameters(source_ctxNumParams ctx)cv`;`args:V list`;`(iws:(kname->num)->num->num)phi`;
    `cs:num->(constant_val#num)list`;`outs:num->(source_nest_kind list#kexpr)list`;`m:num`;`ctor:constant_val`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_recorded_unitlike_value_theorems=["SOURCE_RECORDED_NAMED_UNITLIKE",SOURCE_RECORDED_NAMED_UNITLIKE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED UNITLIKE VALUE VERIFIED] %s\n%!" name)source_recorded_unitlike_value_theorems;;
