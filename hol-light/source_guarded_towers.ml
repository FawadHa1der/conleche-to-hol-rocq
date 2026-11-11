(* Constructor result indices are imposed by a final truth-value field. The
   stored payload contains its proof point before the uniform unit terminator. *)
open Con_leche;;
open Source_hole_spines;;
open Source_tuple_values;;
open Source_field_towers;;
let SOURCE_GUARDED_TOWER = new_recursive_definition list_RECURSION
 `(!S cval env phi rho w q. source_guardedTower S cval env phi rho w [] q=
    c_sigmaSet(st_core S)w(st_truthVal S(q rho))(\x. c_unitSetAt(st_core S)w)) /\
  (!S cval env phi rho w A fs q. source_guardedTower S cval env phi rho w(CONS A fs)q=
    c_sigmaSet(st_core S)w(interp S cval env A phi rho)
      (\x. source_guardedTower S cval env phi(vpush x rho)w fs q))`;;
let SOURCE_GUARDED_TOWER_MEMBERS = prove
 (`!fs S cval env phi rho w q z. SetTheory S ==>
   (st_mem S z(source_guardedTower S cval env phi rho w fs q) <=>
    ?xs. source_spineFit S cval env phi rho fs xs /\ q(source_consValues xs rho) /\
      z=source_tupW S w(APPEND xs[st_pt S]))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SOURCE_GUARDED_TOWER;SOURCE_SIGMA_MEMBERS;SOURCE_UNIT_MEMBERS;ST_MEM_TRUTHVAL;
      SOURCE_SPINE_FIT;SOURCE_CONS_VALUES] THEN
    ASM_CASES_TAC `w=0` THEN ASM_REWRITE_TAC[SOURCE_TUP_W;SOURCE_MK_TOWER;APPEND] THEN
    MESON_TAC[SOURCE_CONS_VALUES;APPEND;SOURCE_MK_TOWER];
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_GUARDED_TOWER;SOURCE_SIGMA_MEMBERS] THEN
    REWRITE_TAC[SOURCE_SPINE_FIT_SHAPE] THEN ASM_CASES_TAC `w=0` THEN
    ASM_REWRITE_TAC[SOURCE_TUP_W;SOURCE_MK_TOWER;SOURCE_CONS_VALUES;APPEND] THEN
    MESON_TAC[SOURCE_CONS_VALUES;APPEND;SOURCE_MK_TOWER]]);;
let SOURCE_GUARDED_TOWER_MONO = prove
 (`!S cval env phi r fs w q. SetTheory S /\ source_teleMono S cval env phi r fs /\
   (!s s'. source_underTele S cval env phi r fs s s' /\ q s ==> q s') ==>
   !rho rho'. r rho rho' ==>
    source_subsetV S(source_guardedTower S cval env phi rho w fs q)
      (source_guardedTower S cval env phi rho' w fs q)`,
  REWRITE_TAC[SOURCE_SUBSET_V] THEN
  MESON_TAC[SOURCE_GUARDED_TOWER_MEMBERS;SOURCE_SPINE_FIT_MONO;SOURCE_UNDER_TELE_VALUES]);;
let SOURCE_INDEX_VALUE = new_definition
 `source_indexValue S cval env phi iw rho es=source_tupW S iw(MAP(\e. interp S cval env e phi rho)es)`;;
let SOURCE_CTOR_FIBRE = new_definition
 `source_ctorFibre S cval env phi w iw rho fs es idx=
   source_guardedTower S cval env phi rho w fs(\sigma. source_indexValue S cval env phi iw sigma es=idx)`;;
let SOURCE_CTOR_FIBRE_MEMBERS = prove
 (`!S cval env phi w iw rho fs es idx z. SetTheory S ==>
   (st_mem S z(source_ctorFibre S cval env phi w iw rho fs es idx) <=>
    ?xs. source_spineFit S cval env phi rho fs xs /\
      source_indexValue S cval env phi iw(source_consValues xs rho)es=idx /\
      z=source_tupW S w(APPEND xs[st_pt S]))`,
  SIMP_TAC[SOURCE_CTOR_FIBRE;SOURCE_GUARDED_TOWER_MEMBERS]);;
let SOURCE_CTOR_PROP_NIL = prove
 (`!S cval env phi iw rho es idx z. SetTheory S ==>
   (st_mem S z(source_ctorFibre S cval env phi 0 iw rho [] es idx) <=>
    z=st_pt S /\ source_indexValue S cval env phi iw rho es=idx)`,
  SIMP_TAC[SOURCE_CTOR_FIBRE_MEMBERS;SOURCE_SPINE_FIT;SOURCE_CONS_VALUES;SOURCE_TUP_W] THEN MESON_TAC[SOURCE_CONS_VALUES]);;
let SOURCE_PROP_SINGLE_INDEX = prove
 (`!S cval env phi iw rho a. SetTheory S /\ ~(iw=0) ==>
   (st_mem S(st_pt S)(source_ctorFibre S cval env phi 0 iw rho[][EBVar 0](source_mkTower S[a])) <=> rho 0=a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CTOR_PROP_NIL;SOURCE_INDEX_VALUE;MAP;interp;SOURCE_TUP_W] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `[rho 0:V]=[a]` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_TOWER_INJECTIVE];REWRITE_TAC[CONS_11]];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CTOR_FIBRE_MONO = prove
 (`!S cval env phi r fs es w iw. SetTheory S /\ source_teleMono S cval env phi r fs /\
   ALL(source_constOn S cval env phi(source_underTele S cval env phi r fs))es ==>
   !rho rho' idx. r rho rho' ==>
    source_subsetV S(source_ctorFibre S cval env phi w iw rho fs es idx)
      (source_ctorFibre S cval env phi w iw rho' fs es idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CTOR_FIBRE] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:(num->V)->(num->V)->bool`;`fs:kexpr list`;`w:num`;
    `\sigma. source_indexValue S cval env phi iw sigma es=idx`] SOURCE_GUARDED_TOWER_MONO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_INDEX_VALUE] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_CONST_MAP_READING];
    DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`]) THEN ASM_REWRITE_TAC[]]);;
let source_guarded_towers_theorems = [
 "SOURCE_GUARDED_TOWER_MEMBERS",SOURCE_GUARDED_TOWER_MEMBERS;
 "SOURCE_GUARDED_TOWER_MONO",SOURCE_GUARDED_TOWER_MONO;
 "SOURCE_CTOR_FIBRE_MEMBERS",SOURCE_CTOR_FIBRE_MEMBERS;
 "SOURCE_CTOR_PROP_NIL",SOURCE_CTOR_PROP_NIL;
 "SOURCE_PROP_SINGLE_INDEX",SOURCE_PROP_SINGLE_INDEX;
 "SOURCE_CTOR_FIBRE_MONO",SOURCE_CTOR_FIBRE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GUARDED TOWERS VERIFIED] %s\n%!" name)source_guarded_towers_theorems;;
