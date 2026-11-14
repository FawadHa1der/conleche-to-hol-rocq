(* Semantic weakening needs the source's syntactic index bounds. The
   stronger annotation frame is supplied only to the erased read identity. *)
open Con_leche;;
open Source_reading_bounds;;
open Source_hole_satisfaction;;
let SOURCE_BOUNDS_LIFT_READ = prove
 (`!d e xs S cval env phi rho. source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt(d+LENGTH xs)e)phi(source_consValues xs rho)=
    interp S cval env(source_readAt d e)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`source_eraseFVarTys e`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_HOLE_LIFT_READ) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_FRAME;SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_BOUNDS_LIST_LIFT_READ = prove
 (`!es d xs S cval env phi rho. ALL(\e. source_fvarRange e<=d /\ source_bvarBound e=0)es ==>
   MAP(\e. interp S cval env(source_readAt(d+LENGTH xs)e)phi(source_consValues xs rho))es=
    MAP(\e. interp S cval env(source_readAt d e)phi rho)es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_BOUNDS_LIFT_READ THEN ASM_MESON_TAC[ALL_MEM]);;
let source_reading_lift_theorems=[
 "SOURCE_BOUNDS_LIFT_READ",SOURCE_BOUNDS_LIFT_READ;
 "SOURCE_BOUNDS_LIST_LIFT_READ",SOURCE_BOUNDS_LIST_LIFT_READ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READING LIFT VERIFIED] %s\n%!" name)source_reading_lift_theorems;;
