(* The concrete stored group frame preserves precisely the root parameter
   interval; no typing premise is needed for the arbitrary bound anchor. *)
open Con_leche;;
open Source_parameter_bound_prefix;;
open Source_parameter_bound_transport;;
open Source_stored_group_slots;;
let SOURCE_LFP_GROUP_PARAMETER_AGREE = prove
 (`!S D phi key grp np d rho rho' X Y. np<=d /\
   (!i. d-np<=i /\ i<d ==> rho i=rho' i) ==>
   !i. (d+LENGTH grp)-np<=i /\ i<d+LENGTH grp ==>
    source_lfpGroupFrame S D phi key grp rho X i=source_lfpGroupFrame S D phi key grp rho' Y i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_FRAME] THEN
  MATCH_MP_TAC SOURCE_PARAMETER_VALUES_AGREE THEN
  ASM_REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH]);;
let SOURCE_LFP_GROUP_PARAMETER_BOUND_EQUAL = prove
 (`!S D phi key grp np d B rho rho' X Y. np<=d /\
   source_parameterBound np(d+LENGTH grp)B /\
   (!i. d-np<=i /\ i<d ==> rho i=rho' i) ==>
   B(source_lfpGroupFrame S D phi key grp rho X)=B(source_lfpGroupFrame S D phi key grp rho' Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_parameterBound np(d+LENGTH(grp:(kname#kexpr)list))(B:(num->V)->V)` THEN
  REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_GROUP_PARAMETER_AGREE THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_GROUP_PARAMETER_BOUND = prove
 (`!S D phi key grp np d B f. np<=d /\ source_parameterBound np(d+LENGTH grp)B ==>
   source_parameterBound np d(\rho. B(source_lfpGroupFrame S D phi key grp rho(f rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_GROUP_PARAMETER_BOUND_EQUAL THEN MAP_EVERY EXISTS_TAC[`np:num`;`d:num`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_GROUP_PARAMETER_ANCHOR = prove
 (`!S D phi key grp np d B rho X. np<=d /\ source_parameterBound np(d+LENGTH grp)B ==>
   B(source_lfpGroupFrame S D phi key grp rho X)=
    B(source_lfpGroupFrame S D phi key grp rho(\m. st_empty S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_GROUP_PARAMETER_BOUND_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`np:num`;`d:num`] THEN ASM_REWRITE_TAC[]);;
let source_stored_group_parameter_bound_theorems=[
 "SOURCE_LFP_GROUP_PARAMETER_AGREE",SOURCE_LFP_GROUP_PARAMETER_AGREE;
 "SOURCE_LFP_GROUP_PARAMETER_BOUND_EQUAL",SOURCE_LFP_GROUP_PARAMETER_BOUND_EQUAL;
 "SOURCE_LFP_GROUP_PARAMETER_BOUND",SOURCE_LFP_GROUP_PARAMETER_BOUND;
 "SOURCE_LFP_GROUP_PARAMETER_ANCHOR",SOURCE_LFP_GROUP_PARAMETER_ANCHOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP PARAMETER BOUND VERIFIED] %s\n%!" name)source_stored_group_parameter_bound_theorems;;
