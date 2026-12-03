(* A fitted normalized constructor spine retains the exact raw selected
   field, its actual positivity derivation and its full annotated context. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_derivation_reading;;
open Source_type_context;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_field_checked;;
open Source_list_inst;;
let SOURCE_POS_TYPED_FIELD_ORIGIN = new_definition
 `source_posTypedFieldOrigin S cval env phi r ctx prog d nd roots rho <=> ?raw kind children.
   source_posDeriv r env ctx(SourcePosField prog d 0 raw kind nd)children /\
   (!t. MEM t children ==> MEM t roots) /\ source_framedTypeAt S cval env phi rho d raw`;;
let SOURCE_POS_TYPED_FIELD_ORIGIN_MONO = prove
 (`!S cval env phi r ctx prog d nd roots roots' rho.
   source_posTypedFieldOrigin S cval env phi r ctx prog d nd roots rho /\
   (!t. MEM t roots ==> MEM t roots') ==>
   source_posTypedFieldOrigin S cval env phi r ctx prog d nd roots' rho`,
  REWRITE_TAC[SOURCE_POS_TYPED_FIELD_ORIGIN] THEN MESON_TAC[]);;
let SOURCE_POS_TYPED_ORIGIN_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e kind nf ts. source_posTypedOriginJ r env ctx(SourcePosField prog dep kb e kind nf)ts <=> T) /\
  (!r env ctx prog base n j cur ks nds body ts.
   source_posTypedOriginJ r env ctx(SourcePosTele prog base n j cur ks nds body)ts <=>
   !S cval phi rho values. SetTheory S /\ source_callsSound S cval env phi r /\
    source_framedTypeAt S cval env phi rho(base+j)cur /\
    source_spineFit S cval env phi rho(source_readFields(base+j)nds)values ==>
   !i nd. source_nthOption nds i=SOME nd ==>
    source_posTypedFieldOrigin S cval env phi r ctx prog(base+j+i)nd ts(source_consValues(source_take i values)rho)) /\
  (!r env ctx prog hi us ds names holes cs ts. source_posTypedOriginJ r env ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!r env ctx prog us ds grp ts. source_posTypedOriginJ r env ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_TYPED_ORIGIN = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posTypedOriginJ r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN REWRITE_TAC[SOURCE_POS_TYPED_ORIGIN_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(base+j)a` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `b:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base+j`;`0`;`a:kexpr`;`k:source_nest_kind`;
     `nd:kexpr`;`ts:source_pos_tree list`;`rho:num->V`]SOURCE_POS_FIELD_READING) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `xr:V list` SUBST_ALL_TAC))
     (ISPEC `values:V list`(cases "list")) THENL
     [ASM_MESON_TAC[SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
    SUBGOAL_THEN `st_mem S x(interp S cval env(source_readAt(base+j)nd)phi rho) /\
     source_spineFit S cval env phi(vpush x rho)(source_readFields(SUC(base+j))nds)xr` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_CONS];ALL_TAC] THEN
    SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush x rho)(base+SUC j)(source_inst1(EFVar(base+j)a)0 b)` ASSUME_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[];ALL_TAC] THEN
    INDUCT_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES] THENL
     [X_GEN_TAC `field:kexpr` THEN REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SOURCE_TAKE_ZERO;SOURCE_CONS_VALUES;SOURCE_POS_TYPED_FIELD_ORIGIN] THEN
      MAP_EVERY EXISTS_TAC[`a:kexpr`;`k:source_nest_kind`;`ts:source_pos_tree list`] THEN
      ASM_REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[];
      X_GEN_TAC `field:kexpr` THEN DISCH_TAC THEN
      MATCH_MP_TAC SOURCE_POS_TYPED_FIELD_ORIGIN_MONO THEN EXISTS_TAC `ts':source_pos_tree list` THEN
      REWRITE_TAC[MEM_APPEND] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`vpush x rho`;`xr:V list`]) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(MP_TAC o SPECL[`i:num`;`field:kexpr`]) THEN
        ASM_REWRITE_TAC[SOURCE_TAKE;NOT_SUC;PRE;SUC_SUB1;SOURCE_CONS_VALUES;ADD_CLAUSES];MESON_TAC[]]]]);;
let SOURCE_POS_TELE_TYPED_FIELD_ORIGIN = prove
 (`!S cval env phi r ctx prog base n j cur ks nds body ts rho values i nd.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)values /\ source_nthOption nds i=SOME nd ==>
   source_posTypedFieldOrigin S cval env phi r ctx prog(base+j+i)nd ts(source_consValues(source_take i values)rho)`,
  MESON_TAC[SOURCE_POS_DERIV_TYPED_ORIGIN;SOURCE_POS_TYPED_ORIGIN_J]);;
let source_positivity_typed_field_origin_theorems=[
 "SOURCE_POS_TYPED_FIELD_ORIGIN_MONO",SOURCE_POS_TYPED_FIELD_ORIGIN_MONO;
 "SOURCE_POS_DERIV_TYPED_ORIGIN",SOURCE_POS_DERIV_TYPED_ORIGIN;
 "SOURCE_POS_TELE_TYPED_FIELD_ORIGIN",SOURCE_POS_TELE_TYPED_FIELD_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TYPED FIELD ORIGIN VERIFIED] %s\n%!" name)source_positivity_typed_field_origin_theorems;;
