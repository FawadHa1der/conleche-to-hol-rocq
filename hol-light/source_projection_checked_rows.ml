(* The constructor loop preserves the exact checked sort row used by the
   projection-table installer, rather than merely a successful check. *)
open Con_leche;;
open Source_block_shape;;
open Source_lambda;;
open Source_former_results;;
open Source_block_constructors;;
open Source_eta_names_block;;
open Source_constructor_indices;;
let SOURCE_SUM_CTORS_SINGLETON_CHECK = prove
 (`!r support env name lps np ni s prop large cvTa cs cv nf sorts.
   source_checkSumCtors r support env name lps np ni s prop large cvTa cs=
    INR([(cv,nf)],[sorts]) ==>
   source_checkSumCtor r support env name lps np ni s prop large cv nf cvTa=INR(cv,sorts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `cs=[(cv:constant_val,nf:num)]` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`cs:(constant_val#num)list`;`r:source_calls`;`support:kenv`;`env:kenv`;
      `name:kname`;`lps:kname list`;`np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;
      `cvTa:constant_val`;`([(cv:constant_val,nf:num)],[sorts:klevel list])`]
      SOURCE_SUM_CTORS_PRESERVES) THEN ASM_REWRITE_TAC[FST] THEN MESON_TAC[];
    UNDISCH_TAC `source_checkSumCtors r support env name lps np ni s prop large cvTa[(cv,nf)]=INR([(cv,nf)],[sorts])` THEN
    REWRITE_TAC[SOURCE_CHECK_SUM_CTORS;SOURCE_BIND_SUCCESS;FST;SND;injectivity "sum";
      PAIR_EQ;CONS_11] THEN MESON_TAC[PAIR]]);;
let SOURCE_BLOCK_CTORS_TABLE_ROWS = prove
 (`!members r support env p css sortss.
   source_checkBlockCtors r support env p members=INR(css,sortss) ==>
   ALL(\entry. ?cvTa. MEM(FST entry,cvTa)members /\
    source_checkSumCtors r support env(cv_name(source_ms_cvT(FST entry)))
     (source_blockLps p)(source_bs_nP p)(source_ms_nIdx(FST entry))
     (source_bs_resSort p)(source_bs_isProp p)(source_bs_large p)cvTa
     (source_ms_ctors(FST entry))=INR(FST(SND entry),SND(SND entry)))
    (source_zip(MAP FST members)(source_zip css sortss))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;injectivity "sum";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MAP;SOURCE_ZIP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(constant_val#num)list#(klevel list)list`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `qs:((constant_val#num)list)list#((klevel list)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `css=CONS(FST(q:(constant_val#num)list#(klevel list)list))
      (FST(qs:((constant_val#num)list)list#((klevel list)list)list)) /\
    sortss=CONS(SND q)(SND qs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PAIR_EQ];ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP;SOURCE_ZIP;ALL;FST;SND] THEN CONJ_TAC THENL
   [EXISTS_TAC `SND(h:source_member_shape#constant_val)` THEN
    ASM_REWRITE_TAC[MEM;PAIR];
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`support:kenv`;`env:kenv`;`p:source_block_shape`;
      `FST(qs:((constant_val#num)list)list#((klevel list)list)list)`;
      `SND(qs:((constant_val#num)list)list#((klevel list)list)list)`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[ALL_MEM;MEM] THEN MESON_TAC[]]);;
let SOURCE_BLOCK_PASS_TABLE_ROW_CHECK = prove
 (`!r fe p isRec q ms cv nf sorts.
   source_checkBlockPass r fe p isRec=INR q /\
   MEM(ms,[(cv,nf)],[sorts])
    (source_zip(source_bs_members(source_passShape q))
      (source_zip(source_passCtors q)(source_passSorts q))) ==>
   ?cvTa. MEM(ms,cvTa)(source_zip(source_bs_members(source_passShape q))(source_passFormers q)) /\
    source_checkSumCtor r(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))
     (cv_name(source_ms_cvT ms))(source_blockLps(source_passShape q))(source_bs_nP(source_passShape q))
     (source_ms_nIdx ms)(source_bs_resSort(source_passShape q))(source_bs_isProp(source_passShape q))
     (source_bs_large(source_passShape q))cv nf cvTa=INR(cv,sorts)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(source_bs_members(source_passShape q))=LENGTH(source_passFormers q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`source_zip(source_bs_members(source_passShape q))(source_passFormers q)`;
    `r:source_calls`;`env:kenv`;`env:kenv`;`source_passShape q`;
    `source_passCtors q`;`source_passSorts q`]SOURCE_BLOCK_CTORS_TABLE_ROWS) THEN
  ASM_SIMP_TAC[SOURCE_ZIP_LEFT] THEN REWRITE_TAC[ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(ms:source_member_shape,[(cv:constant_val,nf:num)],[sorts:klevel list])`) THEN
  ASM_REWRITE_TAC[FST;SND] THEN DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `cvTa:constant_val` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SUM_CTORS_SINGLETON_CHECK THEN
  EXISTS_TAC `source_ms_ctors ms` THEN ASM_REWRITE_TAC[]);;
let source_projection_checked_rows_theorems=[
 "SOURCE_SUM_CTORS_SINGLETON_CHECK",SOURCE_SUM_CTORS_SINGLETON_CHECK;
 "SOURCE_BLOCK_CTORS_TABLE_ROWS",SOURCE_BLOCK_CTORS_TABLE_ROWS;
 "SOURCE_BLOCK_PASS_TABLE_ROW_CHECK",SOURCE_BLOCK_PASS_TABLE_ROW_CHECK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION CHECKED ROWS VERIFIED] %s\n%!" name)source_projection_checked_rows_theorems;;
