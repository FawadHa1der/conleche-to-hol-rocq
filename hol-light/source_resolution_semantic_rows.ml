(* Pair the actual normalized records with their previous-environment field
   semantics. The original carrier, list positions and interpretations agree. *)
open Con_leche;;
open Source_resolution_root;;
let SOURCE_ALL2_CONJOIN = prove
 (`!xs:A list. !ys:B list. !P Q. ALL2 P xs ys /\ ALL2 Q xs ys ==> ALL2(\x y. P x y /\ Q x y)xs ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[ALL2] THEN ASM_MESON_TAC[]);;
let SOURCE_PRIOR_CTOR_FIELDS = new_definition
 `source_priorCtorFields S cval env next out phi rho hi(c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   source_goodFields S cval env phi rho(source_readCtorFields hi(SND c)(SND q)) /\
   (!xs. source_spineFit S next out phi rho(source_readCtorFields hi(SND c)(SND q))xs <=>
      source_spineFit S cval env phi rho(source_readCtorFields hi(SND c)(SND q))xs) /\
   (!w. source_fieldTower S next out phi rho w(source_readCtorFields hi(SND c)(SND q))=
      source_fieldTower S cval env phi rho w(source_readCtorFields hi(SND c)(SND q)))`;;
let SOURCE_SUPPORTED_RECORD_FIELDS_REFLECT = prove
 (`!S cval env next out phi rho hi us ds names holes c q.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\
   ALL(source_constsResolve env)(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr))) /\
   source_ctorRecordSemantic S next out phi rho hi us ds names holes c q ==>
   source_priorCtorFields S cval env next out phi rho hi c q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_goodFields S next out phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTOR_SEMANTIC_FIELDS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PRIOR_CTOR_FIELDS] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVED_GOOD_FIELDS];ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT];ASM_MESON_TAC[SOURCE_RESOLVED_FIELD_TOWER]]);;
let SOURCE_CTOR_ROWS_FIELDS_REFLECT = prove
 (`!S cval env next out phi rho hi us ds names holes cs qs.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\
   ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q)))cs qs /\
   ALL2(source_ctorRecordSemantic S next out phi rho hi us ds names holes)cs qs ==>
   ALL2(source_priorCtorFields S cval env next out phi rho hi)cs qs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr.
    ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q)) /\
    source_ctorRecordSemantic S next out phi rho hi us ds names holes c q` THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUPPORTED_RECORD_FIELDS_REFLECT];MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[ETA_AX]]);;
let SOURCE_ROOT_ROWS_FIELDS_REFLECT = prove
 (`!S cval env next out phi rho hi us ds names holes css outs.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\
   ALL2(ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q))))css outs /\
   ALL2(ALL2(source_ctorRecordSemantic S next out phi rho hi us ds names holes))css outs ==>
   ALL2(ALL2(source_priorCtorFields S cval env next out phi rho hi))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \qs:(source_nest_kind list#kexpr)list.
    ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields hi(SND c)(SND q)))cs qs /\
    ALL2(source_ctorRecordSemantic S next out phi rho hi us ds names holes)cs qs` THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTOR_ROWS_FIELDS_REFLECT];MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[ETA_AX]]);;
let source_resolution_semantic_rows_theorems=[
 "SOURCE_ALL2_CONJOIN",SOURCE_ALL2_CONJOIN;
 "SOURCE_SUPPORTED_RECORD_FIELDS_REFLECT",SOURCE_SUPPORTED_RECORD_FIELDS_REFLECT;
 "SOURCE_CTOR_ROWS_FIELDS_REFLECT",SOURCE_CTOR_ROWS_FIELDS_REFLECT;
 "SOURCE_ROOT_ROWS_FIELDS_REFLECT",SOURCE_ROOT_ROWS_FIELDS_REFLECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION SEMANTIC ROWS VERIFIED] %s\n%!" name)source_resolution_semantic_rows_theorems;;
