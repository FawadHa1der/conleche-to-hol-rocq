(* Member-local constructor tags and the actual countable sum of their
   dependent payload fibres. Out-of-range constructor indices contribute the
   empty set. Payload and result-index universes remain independent. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_taggedsum;;
open Source_block_telescope;;
open Source_nest_syntax;;
open Source_tuple_values;;
open Source_guarded_towers;;
let SOURCE_SUM_MEMBERS = prove
 (`!S w f z. SetTheory S ==>
   (st_mem S z(c_sumSet(st_core S)w f) <=>
    ?j a. st_mem S a(f j) /\ z=if w=0 then st_pt S else c_inj(st_core S)j a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY;st_mem;st_pt] THEN DISCH_TAC THEN
  ASM_CASES_TAC `w=0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[C_SUMSET_ZERO_ELIM;C_PT_MEM_SUMSET_ZERO];
    ASM_MESON_TAC[C_SUMSET_ELIM;C_INJ_MEM]]);;
let SOURCE_SUM_FIBRE = new_definition
 `source_sumFibre S cval env phi w iw rho fss ess idx j=
   match source_nthOption fss j with
    NONE -> st_empty S
   | SOME fs -> source_ctorFibre S cval env phi w iw rho fs(source_getDefault ess j[])idx`;;
let SOURCE_BLOCK_FIBRE = new_definition
 `source_blockFibre S cval env phi w iw rho fss ess idx=
   c_sumSet(st_core S)w(source_sumFibre S cval env phi w iw rho fss ess idx)`;;
let SOURCE_INJECTION = new_definition
 `source_injection S w j xs=if w=0 then st_pt S else c_inj(st_core S)j(source_mkTower S(APPEND xs[st_pt S]))`;;
let SOURCE_SUM_FIBRE_MEMBERS = prove
 (`!S cval env phi w iw rho fss ess idx j z. SetTheory S ==>
   (st_mem S z(source_sumFibre S cval env phi w iw rho fss ess idx j) <=>
    ?fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx /\
     z=source_tupW S w(APPEND xs[st_pt S]))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_SUM_FIBRE] THEN
  STRUCT_CASES_TAC(ISPEC `source_nthOption(fss:(kexpr list)list)j`(cases "option")) THEN
  ASM_SIMP_TAC[ST_NOT_MEM_EMPTY;SOURCE_CTOR_FIBRE_MEMBERS;distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_BLOCK_FIBRE_MEMBERS = prove
 (`!S cval env phi w iw rho fss ess idx z. SetTheory S ==>
   (st_mem S z(source_blockFibre S cval env phi w iw rho fss ess idx) <=>
    ?j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx /\
     z=source_injection S w j xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE;SOURCE_SUM_MEMBERS;SOURCE_SUM_FIBRE_MEMBERS] THEN
  ASM_CASES_TAC `w=0` THEN ASM_REWRITE_TAC[SOURCE_INJECTION;SOURCE_TUP_W] THEN MESON_TAC[]);;
let SOURCE_INJECTION_INJECTIVE = prove
 (`!S w j xs j' ys. SetTheory S /\ ~(w=0) /\ source_injection S w j xs=source_injection S w j' ys ==>
   j=j' /\ xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:num)=j' /\ source_mkTower S(APPEND xs[st_pt S])=source_mkTower S(APPEND ys[st_pt S])` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`st_core S:V set_core`;`j:num`;`j':num`;
      `source_mkTower S(APPEND xs[st_pt S])`;`source_mkTower S(APPEND ys[st_pt S])`] C_INJ_INJ) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `source_injection S w j xs=source_injection S w j' ys` THEN ASM_REWRITE_TAC[SOURCE_INJECTION];
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `APPEND (xs:V list)[st_pt S]=APPEND ys[st_pt S]` MP_TAC THENL
     [MATCH_MP_TAC(ISPECL[`APPEND (xs:V list)[st_pt S]`;`APPEND (ys:V list)[st_pt S]`;`S:st_ops`] SOURCE_TOWER_INJECTIVE) THEN
      ASM_REWRITE_TAC[];REWRITE_TAC[APPEND_RCANCEL]]]);;
let SOURCE_BLOCK_FIBRE_MONO = prove
 (`!S cval env phi r w iw fss ess. SetTheory S /\
   (!j fs. source_nthOption fss j=SOME fs ==>
    source_teleMono S cval env phi r fs /\
    ALL(source_constOn S cval env phi(source_underTele S cval env phi r fs))(source_getDefault ess j[])) ==>
   !rho rho' idx. r rho rho' ==>
    source_subsetV S(source_blockFibre S cval env phi w iw rho fss ess idx)
      (source_blockFibre S cval env phi w iw rho' fss ess idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_SUBSET_V] THEN X_GEN_TAC `z:V` THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE;SOURCE_SUM_MEMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `a:V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`a:V`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `st_mem S a(source_sumFibre S cval env phi w iw rho fss ess idx j)` THEN
  REWRITE_TAC[SOURCE_SUM_FIBRE] THEN
  MP_TAC(ISPEC `source_nthOption(fss:(kexpr list)list)j`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `fs:kexpr list` ASSUME_TAC)) THEN
  ASM_SIMP_TAC[ST_NOT_MEM_EMPTY] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:(num->V)->(num->V)->bool`;`fs:kexpr list`;`source_getDefault ess j[]:kexpr list`;`w:num`;`iw:num`]
    SOURCE_CTOR_FIBRE_MONO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`;`idx:V`]) THEN
    ASM_REWRITE_TAC[SOURCE_SUBSET_V] THEN MESON_TAC[]]);;
let source_ctor_sums_theorems = [
 "SOURCE_SUM_MEMBERS",SOURCE_SUM_MEMBERS;
 "SOURCE_SUM_FIBRE_MEMBERS",SOURCE_SUM_FIBRE_MEMBERS;
 "SOURCE_BLOCK_FIBRE_MEMBERS",SOURCE_BLOCK_FIBRE_MEMBERS;
 "SOURCE_INJECTION_INJECTIVE",SOURCE_INJECTION_INJECTIVE;
 "SOURCE_BLOCK_FIBRE_MONO",SOURCE_BLOCK_FIBRE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR SUMS VERIFIED] %s\n%!" name)source_ctor_sums_theorems;;
