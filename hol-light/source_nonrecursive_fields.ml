(* Syntactic absence of inductive holes gives empty support for a constructor.
   Binder shifts are tracked through its actual dependent field telescope. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_guarded_towers;;
open Source_ctor_access;;
let SOURCE_AFTER_HOLES = new_recursive_definition list_RECURSION
 `(!p:num->bool. source_afterHoles p([]:kexpr list)=p) /\
  (!p A fs. source_afterHoles p(CONS A fs)=source_afterHoles(source_shiftHole p)fs)`;;
let SOURCE_TELE_NO_HOLES = new_recursive_definition list_RECURSION
 `(!p:num->bool. source_teleNoHoles p[] <=> T) /\
  (!p A fs. source_teleNoHoles p(CONS A fs) <=> source_noHoles p A /\ source_teleNoHoles(source_shiftHole p)fs)`;;
let SOURCE_AGREES_OFF_TELE = prove
 (`!fs S cval env phi r p. source_agreesOff r p ==>
   source_agreesOff(source_underTele S cval env phi r fs)(source_afterHoles p fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_UNDER_TELE;SOURCE_AFTER_HOLES] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_AGREES_OFF_UNDER THEN ASM_REWRITE_TAC[]);;
let SOURCE_TELE_NO_HOLES_MONO = prove
 (`!fs S cval env phi r p. source_agreesOff r p /\ source_teleNoHoles p fs ==>
   source_teleMono S cval env phi r fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_NO_HOLES;SOURCE_TELE_MONO] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CONST_ON_MONO THEN MATCH_MP_TAC SOURCE_CONST_ON_NO_HOLES THEN
    EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `source_shiftHole p` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_AGREES_OFF_UNDER THEN ASM_REWRITE_TAC[]]);;
let SOURCE_ALL_NO_HOLES_CONST = prove
 (`!es S cval env phi r p. source_agreesOff r p /\ ALL(source_noHoles p)es ==>
   ALL(source_constOn S cval env phi r)es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CONST_ON_NO_HOLES THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NO_HOLES_SPINE_TRANSPORT = prove
 (`!S cval env phi p rho rho' fs es xs iw. source_agreeOff p rho rho' /\
   source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))es /\
   source_spineFit S cval env phi rho fs xs ==>
   source_spineFit S cval env phi rho' fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs rho)es=
    source_indexValue S cval env phi iw(source_consValues xs rho')es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_agreesOff(source_agreeOff p)p` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_AGREES_OFF];ALL_TAC] THEN
  SUBGOAL_THEN `source_underTele S cval env phi(source_agreeOff p)fs
    (source_consValues xs rho)(source_consValues xs rho')` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_UNDER_TELE_VALUES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `phi:kname->num`;`source_agreeOff p:(num->V)->(num->V)->bool`] SOURCE_SPINE_FIT_MONO) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SOURCE_TELE_NO_HOLES_MONO THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`;`xs:V list`]) THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_INDEX_VALUE] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SOURCE_CONST_MAP_READING THEN
    EXISTS_TAC `source_underTele S cval env phi(source_agreeOff p)fs` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_ALL_NO_HOLES_CONST THEN
    EXISTS_TAC `source_afterHoles p fs` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_AGREES_OFF_TELE THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NO_HOLES_FIT_ACC = prove
 (`!S cval env phi w k iws indices frame fields results p. SetTheory S /\
   (!x y. c_inTupleSpace(st_core S)w k indices x /\ c_inTupleSpace(st_core S)w k indices y ==>
    source_agreeOff p(frame x)(frame y)) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault(results m)j[])) ==>
   source_ctorFitAcc S cval env phi w k iws indices frame fields results(st_empty S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CTOR_FIT_ACC] THEN
  X_GEN_TAC `x:num->V` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`j:num`;`fs:kexpr list`;`xs:V list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`st_empty S`;`\q:V. (0,st_pt S,st_pt S)`] THEN
  ASM_SIMP_TAC[c_subset;GSYM st_mem;ST_NOT_MEM_EMPTY] THEN
  X_GEN_TAC `y:num->V` THEN DISCH_TAC THEN
  UNDISCH_TAC `source_ctorFitsAt S cval env phi iws frame fields results x m idx j fs xs` THEN
  REWRITE_TAC[SOURCE_CTOR_FITS_AT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `p:num->bool`;`(frame:(num->V)->num->V)x`;`(frame:(num->V)->num->V)y`;`fs:kexpr list`;
   `source_getDefault((results:num->(kexpr list)list)m)j[]`;`xs:V list`;`(iws:num->num)m`]
    SOURCE_NO_HOLES_SPINE_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;
let source_nonrecursive_fields_theorems = [
 "SOURCE_AGREES_OFF_TELE",SOURCE_AGREES_OFF_TELE;
 "SOURCE_TELE_NO_HOLES_MONO",SOURCE_TELE_NO_HOLES_MONO;
 "SOURCE_ALL_NO_HOLES_CONST",SOURCE_ALL_NO_HOLES_CONST;
 "SOURCE_NO_HOLES_SPINE_TRANSPORT",SOURCE_NO_HOLES_SPINE_TRANSPORT;
 "SOURCE_NO_HOLES_FIT_ACC",SOURCE_NO_HOLES_FIT_ACC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE FIELDS VERIFIED] %s\n%!" name)source_nonrecursive_fields_theorems;;
