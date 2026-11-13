(* Connect the concrete payload equations to the exact pinned field helper. *)
open Con_leche;;
open Source_injection_projection;;
open Source_single_fibre_eta;;
open Source_ctor_projection_value;;
let SOURCE_INJECTION_FIELD = prove
 (`!S w j xs i. SetTheory S /\ ~(w=0) /\ i<LENGTH xs ==>
   st_field S(SUC i)(source_injection S w j xs)=EL i xs`,
  REWRITE_TAC[ST_FIELD_PROJ] THEN MATCH_ACCEPT_TAC SOURCE_INJECTION_PROJ);;
let SOURCE_INJECTION_FIELDS = prove
 (`!S w j xs. SetTheory S /\ ~(w=0) ==>
   MAP(\i. st_field S(SUC i)(source_injection S w j xs))(source_indices(LENGTH xs))=xs`,
  REWRITE_TAC[ST_FIELD_PROJ] THEN MATCH_ACCEPT_TAC SOURCE_INJECTION_PROJECTIONS);;
let SOURCE_NAMED_CTOR_FIELD = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi values xs i.
   SetTheory S /\ LENGTH values=LENGTH(source_formerParameters(source_ctxNumParams ctx)cv) /\
   LENGTH xs=LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed) /\ i<LENGTH xs /\
   spine_slots S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs) /\
   ~(st_field S(SUC i)(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)
      (APPEND values xs))=st_pt S) ==>
   st_field S(SUC i)(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)
      (APPEND values xs))=EL i xs`,
  REWRITE_TAC[ST_FIELD_PROJ] THEN MATCH_ACCEPT_TAC SOURCE_NAMED_CTOR_PROJECTION);;
let SOURCE_SINGLE_FIBRE_FIELD_ETA = prove
 (`!S cval env phi w iw rho fs ess idx xs major.
   SetTheory S /\ source_goodFields S cval env phi rho fs /\
   source_spineFit S cval env phi rho fs xs /\
   st_mem S major(source_blockFibre S cval env phi w iw rho[fs]ess idx) /\
   ~(major=st_pt S) /\
   ALL2(source_weakEq S)xs(MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs))) ==>
   source_injection S w 0 xs=major`,
  REWRITE_TAC[ST_FIELD_PROJ] THEN MATCH_ACCEPT_TAC SOURCE_SINGLE_FIBRE_ETA);;
let source_ctor_fields_exact_theorems=[
 "SOURCE_INJECTION_FIELD",SOURCE_INJECTION_FIELD;
 "SOURCE_INJECTION_FIELDS",SOURCE_INJECTION_FIELDS;
 "SOURCE_NAMED_CTOR_FIELD",SOURCE_NAMED_CTOR_FIELD;
 "SOURCE_SINGLE_FIBRE_FIELD_ETA",SOURCE_SINGLE_FIBRE_FIELD_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR FIELDS EXACT VERIFIED] %s\n%!" name)source_ctor_fields_exact_theorems;;
