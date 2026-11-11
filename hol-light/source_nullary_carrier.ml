(* A constant nonrecursive operator has a subsingleton nullary member.
   Both the actual LFP intersection and its empty fallback are covered;
   no global closed-model witness is assumed. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_ctor_operator;;
let SOURCE_NULLARY_FIELDS_INDEX = prove
 (`!j (fs:kexpr list). source_nthOption[[]]j=SOME fs ==> j=0 /\ fs=[]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT_SUC_LE;LE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EL;HD] THEN ASM_MESON_TAC[EL;HD]);;
let SOURCE_NULLARY_FIBRE_VALUE = prove
 (`!S cval env phi w iw rho ess idx z. SetTheory S /\
   st_mem S z(source_blockFibre S cval env phi w iw rho[[]]ess idx) ==>
   z=source_injection S w 0 []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`w:num`;`iw:num`;
    `rho:num->V`;`[[]]:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`z:V`] SOURCE_BLOCK_FIBRE_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `j=0 /\ (fs:kexpr list)=[]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NULLARY_FIELDS_INDEX];ALL_TAC] THEN
  UNDISCH_TAC `source_spineFit S cval env phi rho fs xs` THEN ASM_REWRITE_TAC[SOURCE_SPINE_FIT] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_NULLARY_FIBRE_STRICT = prove
 (`!S cval env phi w iw rho ess idx. SetTheory S ==>
   st_mem S(source_blockFibre S cval env phi w iw rho[[]]ess idx)(c_strictU(st_core S)w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_FIBRE_STRICT THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_NULLARY_FIELDS_INDEX;SOURCE_FIELD_BOUNDS]);;
let SOURCE_CONSTANT_TUPLE_PATCH = prove
 (`!S w k indices F l m. SetTheory S /\ c_isClosedTuple(st_core S)w k indices F l /\
   (!x y n. F x n=F y n) /\ c_mem(st_core S)(F l m)(c_famSpace(st_core S)w(indices m)) ==>
   c_isClosedTuple(st_core S)w k indices F(\n. if n=m then F l m else l n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_isClosedTuple] THEN CONJ_TAC THENL
   [REWRITE_TAC[c_inTupleSpace] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[c_isClosedTuple;c_inTupleSpace];
    REWRITE_TAC[c_tupleLe;c_famLe;c_subset] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[c_isClosedTuple;c_tupleLe;c_famLe;c_subset]]);;
let SOURCE_NULLARY_CARRIER_VALUE = prove
 (`!S cval env phi w k iws indices frame fields results m idx z.
   SetTheory S /\ (!x y n. source_ctorOperator S cval env phi w iws indices frame fields results x n=
     source_ctorOperator S cval env phi w iws indices frame fields results y n) /\
   m<k /\ fields m=[[]] /\ st_mem S idx(indices m) /\
   st_mem S z(st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx) ==>
   z=source_injection S w 0 []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?l. c_isClosedTuple(st_core S)w k indices
    (source_ctorOperator S cval env phi w iws indices frame fields results)l` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `l:num->V` ASSUME_TAC);ALL_TAC] THENL
   [SUBGOAL_THEN `c_isClosedTuple(st_core S)w k indices
      (source_ctorOperator S cval env phi w iws indices frame fields results)
      (\n. if n=m then source_ctorOperator S cval env phi w iws indices frame fields results l m else l n)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CONSTANT_TUPLE_PATCH THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN REWRITE_TAC[SOURCE_CTOR_OPERATOR] THEN MATCH_MP_TAC C_FAMOF_MEM_FAMSPACE THEN
      ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[SOURCE_NULLARY_FIBRE_STRICT];ALL_TAC] THEN
    MP_TAC(ISPECL[`st_core S:V set_core`;`w:num`;`k:num`;`indices:num->V`;
      `source_ctorOperator S cval env phi w iws indices frame fields results`;
      `\n. if n=m then source_ctorOperator S cval env phi w iws indices frame fields results l m else l n`]
      C_LFPTUPLE_LE) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY;c_tupleLe;c_famLe;c_subset;GSYM st_mem;GSYM st_app;GSYM SOURCE_CTOR_CARRIER] THEN
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `idx:V`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:V`) THEN
    ASM_SIMP_TAC[SOURCE_OPERATOR_FIBRE] THEN ASM_MESON_TAC[SOURCE_NULLARY_FIBRE_VALUE];
    UNDISCH_TAC `st_mem S z(st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx)` THEN
    ASM_REWRITE_TAC[SOURCE_CTOR_CARRIER;c_lfpTuple;st_mem;st_app] THEN
    ASM_SIMP_TAC[C_APP_FAMOF;GSYM SET_THEORY;GSYM st_mem] THEN
    ASM_SIMP_TAC[st_mem;C_NOT_MEM_EMPTY;GSYM SET_THEORY]]);;
let SOURCE_NULLARY_CARRIER_SUBSINGLETON = prove
 (`!S cval env phi w k iws indices frame fields results m idx x y.
   SetTheory S /\ (!a b n. source_ctorOperator S cval env phi w iws indices frame fields results a n=
     source_ctorOperator S cval env phi w iws indices frame fields results b n) /\
   m<k /\ fields m=[[]] /\ st_mem S idx(indices m) /\
   st_mem S x(st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx) /\
   st_mem S y(st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx) ==> x=y`,
  MESON_TAC[SOURCE_NULLARY_CARRIER_VALUE]);;
let source_nullary_carrier_theorems = [
 "SOURCE_NULLARY_FIELDS_INDEX",SOURCE_NULLARY_FIELDS_INDEX;
 "SOURCE_NULLARY_FIBRE_VALUE",SOURCE_NULLARY_FIBRE_VALUE;
 "SOURCE_NULLARY_FIBRE_STRICT",SOURCE_NULLARY_FIBRE_STRICT;
 "SOURCE_CONSTANT_TUPLE_PATCH",SOURCE_CONSTANT_TUPLE_PATCH;
 "SOURCE_NULLARY_CARRIER_VALUE",SOURCE_NULLARY_CARRIER_VALUE;
 "SOURCE_NULLARY_CARRIER_SUBSINGLETON",SOURCE_NULLARY_CARRIER_SUBSINGLETON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NULLARY CARRIER VERIFIED] %s\n%!" name)source_nullary_carrier_theorems;;
