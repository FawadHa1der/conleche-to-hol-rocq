(* The constructor assignment is a total finite lookup in the actual stored
   records. Successful records select the already constructed curried value. *)
open Con_leche;;
open Source_ctor_entry_records;;
open Source_recorded_ctor_assignment;;
let SOURCE_RECORDED_CTOR_VALUE = new_definition
 `source_recordedCtorValue S cval env next out ctx iws p outs cv phi=
   match source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs) with
   NONE -> st_empty S
   | SOME(v,m,j,nf,closed) -> source_namedRecordedCtor S cval env next out ctx iws p outs v nf j closed phi`;;
let SOURCE_RECORDED_CTOR_SELECTED = prove
 (`!p outs cv nf. MEM(cv,nf)(source_allCtors p) ==>
   ?m j n closed.
    source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,n,closed) /\
    MEM(cv,m,j,n,closed)(source_recordedCtorEntries p outs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?e:constant_val#num#num#num#kexpr.
    source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME e` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FIND_EXISTS THEN
    MP_TAC(SPECL[`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`cv:constant_val`;`nf:num`]
     SOURCE_CTOR_ENTRIES_COVER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `closed:kexpr` ASSUME_TAC))) THEN
    EXISTS_TAC `(cv:constant_val,m:num,j:num,nf:num,closed:kexpr)` THEN ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:constant_val`(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `j:num`
    (X_CHOOSE_THEN `n:num`(X_CHOOSE_THEN `closed:kexpr` ASSUME_TAC))))) THEN
  MP_TAC(ISPECL[`source_recordedCtorEntries p(outs:((source_nest_kind list#kexpr)list)list)`;
    `\e:constant_val#num#num#num#kexpr. FST e=cv`;`(v:constant_val,m:num,j:num,n:num,closed:kexpr)`]SOURCE_FIND_SOME) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`m:num`;`j:num`;`n:num`;`closed:kexpr`] THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_CTOR_VALUE_RUN = prove
 (`!S cval env next out ctx iws p outs cv m j nf closed phi.
   source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,nf,closed) ==>
   source_recordedCtorValue S cval env next out ctx iws p outs cv phi=
    source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi`,
  SIMP_TAC[SOURCE_RECORDED_CTOR_VALUE]);;
let source_ctor_entry_values_theorems=[
 "SOURCE_RECORDED_CTOR_SELECTED",SOURCE_RECORDED_CTOR_SELECTED;
 "SOURCE_RECORDED_CTOR_VALUE_RUN",SOURCE_RECORDED_CTOR_VALUE_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ENTRY VALUES VERIFIED] %s\n%!" name)source_ctor_entry_values_theorems;;
