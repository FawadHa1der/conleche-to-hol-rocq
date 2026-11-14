(* A structural invariant of the concrete retained positivity table.
   The field-loop lemma is an induction interface for the actual fueled walk. *)
open Con_leche;;
open Source_field_frames;;
open Source_nested_range;;
let SOURCE_NFS_RANGE = new_definition
 `source_nfsRange np st <=> ALL(\nf. source_fvarRange(source_nfType nf)<=np)(source_stateCtorNfs st)`;;
let SOURCE_NFS_RANGE_EMPTY = prove
 (`!np. source_nfsRange np source_emptyNestState`,
  REWRITE_TAC[SOURCE_NFS_RANGE;SOURCE_NEST_EMPTY_STATE;SOURCE_STATECTORNFS;ALL]);;
let SOURCE_NFS_RANGE_REKEY = prove
 (`!np st keys active. source_nfsRange np st ==>
   source_nfsRange np(SourceNestState keys active(source_stateCtorNfs st))`,
  REWRITE_TAC[SOURCE_NFS_RANGE;SOURCE_STATECTORNFS]);;
let SOURCE_NFS_RANGE_RECORD = prove
 (`!np st nf. source_nfsRange np st /\ source_fvarRange(source_nfType nf)<=np ==>
   source_nfsRange np(SourceNestState(source_stateKeys st)(source_stateActive st)(APPEND(source_stateCtorNfs st)[nf]))`,
  REWRITE_TAC[SOURCE_NFS_RANGE;SOURCE_STATECTORNFS;ALL_APPEND;ALL] THEN MESON_TAC[]);;
let SOURCE_NEST_FIELDS_RANGE_STATE = prove
 (`!n np rec prog base j cur st ks fs body st'.
   source_frame(base+j)cur /\ source_nfsRange np st /\
   (!dep e before q. source_frame dep e /\ source_nfsRange np before /\ rec prog dep 0 e before=INR q ==>
      source_nfsRange np(SND(SND q))) /\
   source_nestFields rec prog base n j cur st=INR(ks,(fs,(body,st'))) ==> source_nfsRange np st'`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame(base+j)(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_frame(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfsRange np(SND(SND(x:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`np:num`;`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
    `SND(SND(x:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;PAIR] THEN ASM_MESON_TAC[PAIR]);;
let source_range_table_state_theorems=[
 "SOURCE_NFS_RANGE_EMPTY",SOURCE_NFS_RANGE_EMPTY;
 "SOURCE_NFS_RANGE_REKEY",SOURCE_NFS_RANGE_REKEY;
 "SOURCE_NFS_RANGE_RECORD",SOURCE_NFS_RANGE_RECORD;
 "SOURCE_NEST_FIELDS_RANGE_STATE",SOURCE_NEST_FIELDS_RANGE_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE TABLE STATE VERIFIED] %s\n%!" name)source_range_table_state_theorems;;
