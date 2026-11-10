(* Recursor name/universe pins, including exact decimal auxiliary suffixes. *)
open Con_leche;;
open Source_inference;;
open Source_literals;;
open Source_declaration_checks;;
open Source_nat_pins;;
open Source_block_shape;;
open Source_block_parts;;
open Source_block_telescope;;
let SOURCE_DECIMAL_FUEL = new_recursive_definition num_RECURSION
 `(!n. source_decimalFuel 0 n=[]) /\
  (!fuel n. source_decimalFuel(SUC fuel)n=if n<10 then [n+48]
    else APPEND(source_decimalFuel fuel(n DIV 10))[n MOD 10+48])`;;
let SOURCE_DECIMAL_BYTES = new_definition
 `source_decimalBytes n=source_decimalFuel(SUC n)n`;;
let SOURCE_AUX_REC_NAME = new_definition
 `source_auxRecName n0 i=NStr n0(APPEND[114;101;99;95](source_decimalBytes(SUC i)))`;;
let SOURCE_BLOCK_WITH_RECS = new_definition
 `source_blockWithRecs p recs=SourceBlockShape(source_bs_members p)recs(source_bs_nP p)(source_bs_elim p)
   (source_bs_resSort p)(source_bs_large p)(source_bs_isProp p)`;;
let SOURCE_BLOCK_REC_LPS_OK = new_definition
 `source_blockRecLpsOk p <=> ALL(\r. cv_lparams(source_rs_cvR r)=
    if source_bs_large p then CONS(source_bs_elim p)(source_blockLps p) else source_blockLps p)(source_bs_recs p)`;;
let SOURCE_BLOCK_REC_NAME_SET_OK = new_definition
 `source_blockRecNameSetOk p <=>
   let want=MAP(\m. NStr(cv_name(source_ms_cvT m))[114;101;99])(source_bs_members p) in
   let got=MAP(\r. cv_name(source_rs_cvR r))(source_bs_recs p) in
   LENGTH got=LENGTH want /\ ALL(\n. MEM n got)want /\ ALL(\n. MEM n want)got`;;
let SOURCE_LIT_GUARD_NAMES = new_definition
 `source_litGuardNames=[natName;natZeroName;natSuccName;source_stringName;stringOfListName;
   listName;listNilName;listConsName;charName;charOfNatName]`;;
let SOURCE_RESERVED_REC_NAME = new_definition
 `source_reservedRecName n <=> MEM n source_reservedBasisNames \/ MEM n source_litGuardNames \/
   MEM n source_natOpNames \/ MEM n source_natWfNames`;;
let SOURCE_BLOCK_REC_NAMES_UNRESERVED = new_definition
 `source_blockRecNamesUnreserved p <=> ALL(\r. ~source_reservedRecName(cv_name(source_rs_cvR r)))(source_bs_recs p)`;;
let SOURCE_TARGET_REC_PINS = new_definition
 `source_targetRecPins p block=
   source_bind(source_guard(source_blockRecLpsOk p)SourceInvalid SourceUndeclaredLevel)(\unused.
   source_bind(source_guard(source_blockRecNamesUnreserved p)SourceInvalid SourceReservedName)(\unused.
   let own=FILTER(\rc. source_rs_tgt rc<source_blockK p)(source_bs_recs p) in
   let aux=FILTER(\rc. ~(source_rs_tgt rc<source_blockK p))(source_bs_recs p) in
   source_bind(source_guard(source_blockRecNameSetOk(source_blockWithRecs p own))SourceInvalid SourceParameterMismatch)(\unused.
   let want=MAP(source_auxRecName(if source_memberNames p=[] then NAnon else HD(source_memberNames p)))(list_of_seq I(LENGTH aux)) in
   let got=MAP(\rc. cv_name(source_rs_cvR rc))aux in
   source_bind(source_guard(LENGTH got=LENGTH want /\ ALL(\n. MEM n got)want /\ ALL(\n. MEM n want)got)SourceInvalid SourceParameterMismatch)(\unused.
   source_bind(source_guard(source_nameNodup(MAP(\rc. cv_name(source_rs_cvR rc))(source_bs_recs p)))SourceInvalid SourceDuplicateName)(\unused.
   match source_blockSplit block with SOME(cvs,cs,rs) ->
    source_guard(LENGTH cvs=source_blockK p /\ LENGTH rs=LENGTH(source_bs_recs p) /\
     MAP(\c. cv_name(FST c))(source_allCtors p)=MAP(\c:constant_val#num#num. cv_name(FST c))cs)SourceInvalid SourceCtorReturn
    | NONE -> source_fail SourceInvalid SourceCtorTelescope)))))`;;
let SOURCE_DECIMAL_DIV_LT = prove
 (`!n. ~(n=0) ==> n DIV 10<n`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RDIV_LT_EQ;ARITH_EQ] THEN
  SUBGOAL_THEN `n*1<n*10` MP_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[MULT_CLAUSES;MULT_SYM]]);;
let SOURCE_DECIMAL_FUEL_STABLE = prove
 (`!n d e. n<d /\ n<e ==> source_decimalFuel d n=source_decimalFuel e n`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(fun ih ->
   MAP_EVERY X_GEN_TAC [`d:num`;`e:num`] THEN
   MP_TAC(SPEC `d:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `d0:num` SUBST_ALL_TAC)) THENL
    [REWRITE_TAC[LT]; ALL_TAC] THEN
   MP_TAC(SPEC `e:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `e0:num` SUBST_ALL_TAC)) THENL
    [REWRITE_TAC[LT]; ALL_TAC] THEN
   REWRITE_TAC[SOURCE_DECIMAL_FUEL] THEN ASM_CASES_TAC `n<10` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   SUBGOAL_THEN `~(n=0)` ASSUME_TAC THENL [ASM_MESON_TAC[EQT_ELIM(NUM_REDUCE_CONV `0<10`)]; ALL_TAC] THEN
   SUBGOAL_THEN `n DIV 10<n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_DECIMAL_DIV_LT]; ALL_TAC] THEN
   AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC(MATCH_MP(SPEC `n DIV 10` ih)(ASSUME `n DIV 10<n`)) THEN
   ASM_MESON_TAC[LT_SUC_LE;LTE_TRANS]));;
let SOURCE_DECIMAL_BYTES_EQUATION = prove
 (`!n. source_decimalBytes n=if n<10 then [n+48] else APPEND(source_decimalBytes(n DIV 10))[n MOD 10+48]`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[SOURCE_DECIMAL_BYTES] THEN GEN_REWRITE_TAC LAND_CONV[SOURCE_DECIMAL_FUEL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DECIMAL_BYTES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_DECIMAL_FUEL_STABLE THEN
  REWRITE_TAC[LT] THEN MATCH_MP_TAC SOURCE_DECIMAL_DIV_LT THEN ASM_MESON_TAC[EQT_ELIM(NUM_REDUCE_CONV `0<10`)]);;
let SOURCE_TARGET_REC_PINS_STATIC = prove
 (`!p block out. source_targetRecPins p block=INR out ==>
   source_blockRecLpsOk p /\ source_blockRecNamesUnreserved p /\
   source_nameNodup(MAP(\rc. cv_name(source_rs_cvR rc))(source_bs_recs p))`,
  REWRITE_TAC[SOURCE_TARGET_REC_PINS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_REC_PINS_PROTECT_OPERATIONS = prove
 (`!p block out rc. source_targetRecPins p block=INR out /\ MEM rc(source_bs_recs p) ==>
   ~MEM(cv_name(source_rs_cvR rc))source_natOpNames /\ ~MEM(cv_name(source_rs_cvR rc))source_natWfNames /\
   ~MEM(cv_name(source_rs_cvR rc))source_litGuardNames`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockRecNamesUnreserved p` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_REC_PINS_STATIC];
    REWRITE_TAC[SOURCE_BLOCK_REC_NAMES_UNRESERVED;GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `rc:source_rec_shape`) THEN
    ASM_REWRITE_TAC[SOURCE_RESERVED_REC_NAME] THEN MESON_TAC[]]);;
let source_rec_names_theorems = [
 "SOURCE_DECIMAL_DIV_LT",SOURCE_DECIMAL_DIV_LT;
 "SOURCE_DECIMAL_FUEL_STABLE",SOURCE_DECIMAL_FUEL_STABLE;
 "SOURCE_DECIMAL_BYTES_EQUATION",SOURCE_DECIMAL_BYTES_EQUATION;
 "SOURCE_TARGET_REC_PINS_STATIC",SOURCE_TARGET_REC_PINS_STATIC;
 "SOURCE_REC_PINS_PROTECT_OPERATIONS",SOURCE_REC_PINS_PROTECT_OPERATIONS];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC NAMES VERIFIED] %s\n%!" name)source_rec_names_theorems;;
