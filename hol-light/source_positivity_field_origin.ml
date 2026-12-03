(* Recover the exact positivity derivation of a selected normalized
   constructor field, retaining inclusion of its child occurrences. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_field_leaf;;
open Source_field_checked;;
let SOURCE_POS_FIELD_ORIGIN = new_definition
 `source_posFieldOrigin r env ctx prog d nd roots <=> ?raw kind children.
   source_posDeriv r env ctx(SourcePosField prog d 0 raw kind nd)children /\
   (!t. MEM t children ==> MEM t roots)`;;
let SOURCE_POS_FIELD_ORIGIN_MONO = prove
 (`!r env ctx prog d nd roots roots'. source_posFieldOrigin r env ctx prog d nd roots /\
   (!t. MEM t roots ==> MEM t roots') ==> source_posFieldOrigin r env ctx prog d nd roots'`,
  REWRITE_TAC[SOURCE_POS_FIELD_ORIGIN] THEN MESON_TAC[]);;
let SOURCE_POS_FIELD_ORIGIN_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e kind nf ts. source_posFieldOriginJ r env ctx(SourcePosField prog dep kb e kind nf)ts <=> T) /\
  (!r env ctx prog base n j cur ks nds body ts. source_posFieldOriginJ r env ctx(SourcePosTele prog base n j cur ks nds body)ts <=>
   !i nd. source_nthOption nds i=SOME nd ==> source_posFieldOrigin r env ctx prog(base+j+i)nd ts) /\
  (!r env ctx prog hi us ds names holes cs ts. source_posFieldOriginJ r env ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!r env ctx prog us ds grp ts. source_posFieldOriginJ r env ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_FIELD_ORIGIN = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posFieldOriginJ r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN REWRITE_TAC[SOURCE_POS_FIELD_ORIGIN_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];
    STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES] THENL
     [X_GEN_TAC `field:kexpr` THEN REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SOURCE_POS_FIELD_ORIGIN] THEN MAP_EVERY EXISTS_TAC[`a:kexpr`;`k:source_nest_kind`;`ts:source_pos_tree list`] THEN
      ASM_REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[];
      X_GEN_TAC `field:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_POS_FIELD_ORIGIN_MONO THEN
      EXISTS_TAC `ts':source_pos_tree list` THEN REWRITE_TAC[MEM_APPEND] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`field:kexpr`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES];MESON_TAC[]]]]);;
let SOURCE_POS_TELE_FIELD_ORIGIN = prove
 (`!r env ctx prog base n j cur ks nds body ts i nd.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\ source_nthOption nds i=SOME nd ==>
   source_posFieldOrigin r env ctx prog(base+j+i)nd ts`,
  MESON_TAC[SOURCE_POS_DERIV_FIELD_ORIGIN;SOURCE_POS_FIELD_ORIGIN_J]);;
let source_positivity_field_origin_theorems=[
 "SOURCE_POS_FIELD_ORIGIN_MONO",SOURCE_POS_FIELD_ORIGIN_MONO;
 "SOURCE_POS_DERIV_FIELD_ORIGIN",SOURCE_POS_DERIV_FIELD_ORIGIN;
 "SOURCE_POS_TELE_FIELD_ORIGIN",SOURCE_POS_TELE_FIELD_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FIELD ORIGIN VERIFIED] %s\n%!" name)source_positivity_field_origin_theorems;;
