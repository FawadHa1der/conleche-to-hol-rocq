(* The concrete recorded nonrecursive family discharges the nullary former's
   subsingleton law, including the curried off-domain empty branch. *)
open Con_leche;;
open Source_constructor_family;;
open Source_unitlike_values;;
let SOURCE_RECORDED_NULLARY_FORMER = prove
 (`!S cval env phi ctx base values iws cs outs m cv q x y.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\ cs m=[cv,0] /\ outs m=[q] /\
   (!m. m<LENGTH(source_ctxNames ctx) ==>
    ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
      (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)))(cs m)(outs m)) /\
   st_mem S x(source_acceptedFormerAt S cval env phi ctx base values iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m) /\
   st_mem S y(source_acceptedFormerAt S cval env phi ctx base values iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m) ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `base:num->V`;`values:V list`;`iws:num->num`;
    `source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs`;
    `source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs`;
    `m:num`;`x:V`;`y:V`]SOURCE_NULLARY_FORMER_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUNDED_NULLARY_FIELDS THEN MAP_EVERY EXISTS_TAC[`cv:constant_val`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_ACCEPTED_OPERATOR THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RECORDED_NULLARY_CURRIED = prove
 (`!S cval env phi ctx base pds args iws cs outs m cv q x y.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\ cs m=[cv,0] /\ outs m=[q] /\
   (!m. m<LENGTH(source_ctxNames ctx) ==>
    ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
      (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)))(cs m)(outs m)) /\
   LENGTH args=LENGTH pds /\
   st_IsTy S(spine_apps S(source_curriedFormer S cval env phi ctx base pds iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m)args) /\
   st_mem S x(spine_apps S(source_curriedFormer S cval env phi ctx base pds iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m)args) /\
   st_mem S y(spine_apps S(source_curriedFormer S cval env phi ctx base pds iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)m)args) ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `base:num->V`;`pds:kexpr list`;`args:V list`;`iws:num->num`;
    `source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs`;
    `source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs`;
    `m:num`;`x:V`;`y:V`]SOURCE_NULLARY_CURRIED_SUBSINGLETON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUNDED_NULLARY_FIELDS THEN MAP_EVERY EXISTS_TAC[`cv:constant_val`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `values:V list` THEN MATCH_MP_TAC SOURCE_RECORDED_ACCEPTED_OPERATOR THEN ASM_REWRITE_TAC[]]);;
let source_recorded_unitlike_theorems=[
 "SOURCE_RECORDED_NULLARY_FORMER",SOURCE_RECORDED_NULLARY_FORMER;
 "SOURCE_RECORDED_NULLARY_CURRIED",SOURCE_RECORDED_NULLARY_CURRIED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED UNITLIKE VERIFIED] %s\n%!" name)source_recorded_unitlike_theorems;;
