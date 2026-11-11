(* Static reconstruction for eta-capable structure values. Weak comparisons
   preserve the source proof-point convention and every graded spine slot. *)
open Con_leche;;
open Spine_model;;
open Plain_rule;;
open Source_inference;;
open Source_major;;
open Source_projection_types;;
open Source_comparison_values;;
let SOURCE_ETA_VALUES = new_definition
 `source_etaValues S cval env <=> !tn former caps c ctor np nf.
   Env_find env tn=SOME(CIIndAll former caps) /\ Env_find env c=SOME(CICtor ctor np nf) /\
   caps_eta caps /\ caps_etaCtor caps=c /\ ~(MEM tn source_reservedBasisNames) /\ ~(MEM c source_reservedBasisNames) /\
   cv_lparams ctor=cv_lparams former ==>
   !phi us vs xs ps major. LENGTH us=LENGTH(cv_lparams ctor) /\ LENGTH vs=LENGTH(cv_lparams former) /\
    uc_equivList us vs=SOME T /\ LENGTH xs=np+nf /\ LENGTH ps=caps_etaParams caps /\
    spine_slots S(source_projectionHead S cval env phi c us)xs /\
    spine_slots S(source_projectionHead S cval env phi tn vs)ps /\
    st_IsTy S(spine_apps S(source_projectionHead S cval env phi tn vs)ps) /\
    st_mem S major(spine_apps S(source_projectionHead S cval env phi tn vs)ps) /\
    ~(spine_apps S(source_projectionHead S cval env phi c us)xs=st_pt S) /\ ~(major=st_pt S) /\
    ALL2(source_weakEq S)(rule_take(caps_etaParams caps)xs)ps /\
    ALL2(source_weakEq S)(rule_drop(caps_etaParams caps)xs)
     (MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps))) ==>
    spine_apps S(source_projectionHead S cval env phi c us)xs=major`;;
let SOURCE_ETA_VALUES_EMPTY = prove
 (`!S cval. source_etaValues S cval Env_empty`,
  REWRITE_TAC[SOURCE_ETA_VALUES;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let source_eta_values_theorems = ["SOURCE_ETA_VALUES_EMPTY",SOURCE_ETA_VALUES_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA VALUES VERIFIED] %s\n%!" name)source_eta_values_theorems;;
