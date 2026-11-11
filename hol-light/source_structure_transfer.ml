(* Unit and eta laws only inspect nonreserved structure heads. This transfer
   criterion is discharged by the exact pinned basis installer below. *)
open Con_leche;;
open Source_unit_types;;
open Source_eta_values;;
let SOURCE_STRUCTURE_HEAD_TRANSFER = prove
 (`!S cval env cval' out n us phi.
   (!n. ~(MEM n source_reservedBasisNames) ==> Env_find out n=Env_find env n) /\
   (!n phi. ~(MEM n source_reservedBasisNames) ==> cval' n phi=cval n phi) /\
   ~(MEM n source_reservedBasisNames) ==>
   source_projectionHead S cval' out phi n us=source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD;interp] THEN ASM_SIMP_TAC[]);;
let SOURCE_UNIT_TYPES_TRANSFER = prove
 (`!S cval env cval' out. source_unitTypes S cval env /\
   (!n. ~(MEM n source_reservedBasisNames) ==> Env_find out n=Env_find env n) /\
   (!n phi. ~(MEM n source_reservedBasisNames) ==> cval' n phi=cval n phi) ==>
   source_unitTypes S cval' out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `source_unitTypes S cval env` THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
  DISCH_THEN(MP_TAC o SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;
let SOURCE_ETA_VALUES_TRANSFER = prove
 (`!S cval env cval' out. source_etaValues S cval env /\
   (!n. ~(MEM n source_reservedBasisNames) ==> Env_find out n=Env_find env n) /\
   (!n phi. ~(MEM n source_reservedBasisNames) ==> cval' n phi=cval n phi) ==>
   source_etaValues S cval' out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  MAP_EVERY X_GEN_TAC[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env tn=SOME(CIIndAll former caps) /\ Env_find env c=SOME(CICtor ctor np nf)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_projectionHead S cval' out phi c us=source_projectionHead S cval env phi c us /\
   source_projectionHead S cval' out phi tn vs=source_projectionHead S cval env phi tn vs` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_STRUCTURE_HEAD_TRANSFER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_etaValues S cval env` THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;
let source_structure_transfer_theorems = [
 "SOURCE_STRUCTURE_HEAD_TRANSFER",SOURCE_STRUCTURE_HEAD_TRANSFER;
 "SOURCE_UNIT_TYPES_TRANSFER",SOURCE_UNIT_TYPES_TRANSFER;
 "SOURCE_ETA_VALUES_TRANSFER",SOURCE_ETA_VALUES_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURE TRANSFER VERIFIED] %s\n%!" name)source_structure_transfer_theorems;;
