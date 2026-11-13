(* Exact projected fields of the concrete named constructor. Graded slots
   recover all domain fits, while the nonpoint field excludes a squashed sum. *)
open Con_leche;;
open Source_ctor_slots;;
open Source_injection_projection;;
let SOURCE_NAMED_CTOR_PROJECTION = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi values xs i.
   SetTheory S /\ LENGTH values=LENGTH(source_formerParameters(source_ctxNumParams ctx)cv) /\
   LENGTH xs=LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed) /\ i<LENGTH xs /\
   spine_slots S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs) /\
   ~(st_proj S(SUC i)(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)
      (APPEND values xs))=st_pt S) ==>
   st_proj S(SUC i)(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)
      (APPEND values xs))=EL i xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)
      (APPEND values xs)=st_pt S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_PROJ_PT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`j:num`;`closed:kexpr`;`phi:kname->num`;`values:V list`;`xs:V list`]SOURCE_NAMED_CTOR_SLOTS_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_INJECTION_PROJ THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_INJECTION]);;
let source_ctor_projection_value_theorems=["SOURCE_NAMED_CTOR_PROJECTION",SOURCE_NAMED_CTOR_PROJECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PROJECTION VALUE VERIFIED] %s\n%!" name)source_ctor_projection_value_theorems;;
