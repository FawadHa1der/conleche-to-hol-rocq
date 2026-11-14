(* Typed actual former spines recover their parameter fit from the concrete
   curried family; zero-index structures then expose their carrier directly. *)
open Con_leche;;
open Source_hole_slots;;
open Source_named_former;;
let SOURCE_NAMED_FORMER_SLOTS = prove
 (`!S cval env ctx cv iws fields results m phi values.
   SetTheory S /\ LENGTH values=LENGTH(source_formerParameters(source_ctxNumParams ctx)cv) /\
   spine_slots S(source_namedFormer S cval env ctx cv iws fields results m phi)values /\
   st_IsTy S(spine_apps S(source_namedFormer S cval env ctx cv iws fields results m phi)values) ==>
   source_spineFit S cval env phi(\i. st_empty S)(source_formerParameters(source_ctxNumParams ctx)cv)values /\
   spine_apps S(source_namedFormer S cval env ctx cv iws fields results m phi)values=
    source_acceptedFormerAt S cval env phi ctx(\i. st_empty S)values(iws phi)fields results m`,
  REWRITE_TAC[SOURCE_NAMED_FORMER;SOURCE_CHECKED_FORMER_VALUE;SOURCE_CURRIED_FORMER] THEN
  MESON_TAC[SOURCE_HOLE_SLOTS_APP;ST_ISTY_NE_PT]);;
let SOURCE_FORMER_AT_NO_INDICES = prove
 (`!S cval env phi ctx rho values iws fields results m. source_contextIndices ctx m=[] ==>
   source_acceptedFormerAt S cval env phi ctx rho values iws fields results m=
    st_app S(source_acceptedCarrier S cval env phi ctx rho values iws fields results m)(source_tupW S(iws m)[])`,
  SIMP_TAC[SOURCE_ACCEPTED_FORMER_AT;SOURCE_HOLE_FAMILY]);;
let SOURCE_EMPTY_INDEX_MEMBER = prove
 (`!S cval env phi ctx rho values iws m. SetTheory S /\ source_contextIndices ctx m=[] ==>
   st_mem S(source_tupW S(iws m)[])(source_acceptedIndexSpace S cval env phi ctx rho values iws m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
  EXISTS_TAC `[]:V list` THEN REWRITE_TAC[SOURCE_SPINE_FIT]);;
let source_former_slots_theorems=[
 "SOURCE_NAMED_FORMER_SLOTS",SOURCE_NAMED_FORMER_SLOTS;
 "SOURCE_FORMER_AT_NO_INDICES",SOURCE_FORMER_AT_NO_INDICES;
 "SOURCE_EMPTY_INDEX_MEMBER",SOURCE_EMPTY_INDEX_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER SLOTS VERIFIED] %s\n%!" name)source_former_slots_theorems;;
