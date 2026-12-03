(* Exact index agreement specializes complete frame transport to the
   true stored carrier while keeping the source constructor payload. *)
open Con_leche;;
open Source_stored_frame_hole_mono;;
open Source_stored_lfp_data;;
open Set_theory_tuple;;
let SOURCE_LFP_FRAME_FULL_TRANS = prove
 (`!S D phi rho sigma X m idx j xs.
   SetTheory S /\
   (!n. n<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho sigma(source_lfpIndices D n)) /\
   (!Y Z m idx j xs. m<source_lfpWidth D /\
    c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)Y /\
    c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)Z /\
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)Y Z /\
    source_lfpFit S D phi rho Y m idx j xs ==> source_lfpFit S D phi sigma Z m idx j xs) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)X /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)X(source_lfpCarrier S D phi sigma) /\
   m<source_lfpWidth D /\ source_lfpFit S D phi rho X m idx j xs ==>
   source_lfpFit S D phi sigma(source_lfpCarrier S D phi sigma)m idx j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n<source_lfpWidth D ==> source_lfpIndexSpace S D phi rho n=source_lfpIndexSpace S D phi sigma n`
   ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_LFP_INDEX_TELE_EQ_SPACE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`X:num->V`;`source_lfpCarrier S D phi sigma`;`m:num`;`idx:V`;`j:num`;`xs:V list`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [UNDISCH_TAC `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)X` THEN
    REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)X(source_lfpCarrier S D phi sigma)` THEN
    REWRITE_TAC[c_tupleLe] THEN ASM_MESON_TAC[]]);;
let source_stored_frame_full_trans_theorems=["SOURCE_LFP_FRAME_FULL_TRANS",SOURCE_LFP_FRAME_FULL_TRANS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FRAME FULL TRANS VERIFIED] %s\n%!" name)source_stored_frame_full_trans_theorems;;
