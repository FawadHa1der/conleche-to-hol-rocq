(* Saturated curried formers inherit the actual nullary LFP law. The operator
   constancy and selected field row remain explicit until the source's raw
   nonrecursive flag and recorded constructor checks discharge them. *)
open Con_leche;;
open Source_curried_former;;
open Source_nullary_carrier;;
open Source_hole_total;;
open Source_unitlike_shape;;
let SOURCE_NULLARY_FORMER_AT = prove
 (`!S cval env phi ctx base values iws fields results m x y.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\ fields m=[[]] /\
   (!a b n. source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
      (source_acceptedIndexSpace S cval env phi ctx base values iws)
      (source_acceptedFrame S cval env phi ctx base values iws)fields results a n=
     source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
      (source_acceptedIndexSpace S cval env phi ctx base values iws)
      (source_acceptedFrame S cval env phi ctx base values iws)fields results b n) /\
   st_mem S x(source_acceptedFormerAt S cval env phi ctx base values iws fields results m) /\
   st_mem S y(source_acceptedFormerAt S cval env phi ctx base values iws fields results m) ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `Level_eval phi(source_ctxSort ctx)`;`LENGTH(source_ctxNames ctx)`;`iws:num->num`;
   `source_acceptedIndexSpace S cval env phi ctx base values iws`;
   `source_acceptedFrame S cval env phi ctx base values iws`;`fields:num->(kexpr list)list`;
   `results:num->(kexpr list)list`;`m:num`;`source_tupW S((iws:num->num)m)[]`;`x:V`;`y:V`]
    SOURCE_NULLARY_CARRIER_SUBSINGLETON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM SOURCE_ACCEPTED_CARRIER] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_SIMP_TAC[SOURCE_ACCEPTED_INDEX_SPACE;SOURCE_FIELD_TOWER_MEMBERS] THEN
      EXISTS_TAC `[]:V list` THEN ASM_REWRITE_TAC[SOURCE_SPINE_FIT];
      UNDISCH_TAC `st_mem S x(source_acceptedFormerAt S cval env phi ctx base values iws fields results m)` THEN
      ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_AT;SOURCE_HOLE_FAMILY];
      UNDISCH_TAC `st_mem S y(source_acceptedFormerAt S cval env phi ctx base values iws fields results m)` THEN
      ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_AT;SOURCE_HOLE_FAMILY]];
    SIMP_TAC[]]);;
let SOURCE_NULLARY_CURRIED_SUBSINGLETON = prove
 (`!S cval env phi ctx base pds args iws fields results m x y.
   SetTheory S /\ m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\ fields m=[[]] /\
   (!values a b n. source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
      (source_acceptedIndexSpace S cval env phi ctx base values iws)
      (source_acceptedFrame S cval env phi ctx base values iws)fields results a n=
     source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
      (source_acceptedIndexSpace S cval env phi ctx base values iws)
      (source_acceptedFrame S cval env phi ctx base values iws)fields results b n) /\
   LENGTH args=LENGTH pds /\ st_IsTy S(spine_apps S(source_curriedFormer S cval env phi ctx base pds iws fields results m)args) /\
   st_mem S x(spine_apps S(source_curriedFormer S cval env phi ctx base pds iws fields results m)args) /\
   st_mem S y(spine_apps S(source_curriedFormer S cval env phi ctx base pds iws fields results m)args) ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`base:num->V`;
   `pds:kexpr list`;`args:V list`;`\values. source_acceptedFormerAt S cval env phi ctx base values iws fields results m`]
    SOURCE_HOLE_TYPED_FULL) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_CURRIED_FORMER] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_NULLARY_FORMER_AT THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `ctx:source_nest_ctx`;`base:num->V`;`args:V list`;`iws:num->num`;
     `fields:num->(kexpr list)list`;`results:num->(kexpr list)list`;`m:num`] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[ST_NOT_MEM_EMPTY]]);;
let source_unitlike_values_theorems = [
 "SOURCE_NULLARY_FORMER_AT",SOURCE_NULLARY_FORMER_AT;
 "SOURCE_NULLARY_CURRIED_SUBSINGLETON",SOURCE_NULLARY_CURRIED_SUBSINGLETON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNITLIKE VALUES VERIFIED] %s\n%!" name)source_unitlike_values_theorems;;
