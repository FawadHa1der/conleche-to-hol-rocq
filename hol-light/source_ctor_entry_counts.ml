(* Every executable constructor entry comes from the stored constructor
   list. Source name uniqueness fixes its field count, including duplicates
   that would otherwise share a constant-value prefix. *)
open Con_leche;;
open Source_ctor_installed_values;;
let SOURCE_CTOR_ENTRY_STORED = prove
 (`!p outs cv m j nf closed. MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) ==>
   MEM(cv,nf)(source_allCtors p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_ENTRIES_MEMBER] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS;SOURCE_FLAT_MEMBER] THEN
  EXISTS_TAC `source_ms_ctors(source_blockMemberAt p m)` THEN CONJ_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `source_blockMemberAt p m` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN ASM_MESON_TAC[MEM_EL];
    SUBGOAL_THEN `(cv:constant_val,nf:num)=EL j(source_ms_ctors(source_blockMemberAt p m))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[PAIR];ASM_MESON_TAC[MEM_EL]]]);;
let SOURCE_CTOR_STORED_COUNT = prove
 (`!cs:(constant_val#num)list. !cv n nf. source_nameNodup(MAP(\c. cv_name(FST c))cs) /\ MEM(cv,n)cs /\ MEM(cv,nf)cs ==> n=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`0`;`Env_empty`;`cv:constant_val`;`n:num`]SOURCE_CTORS_LOOKUP_MEMBER) THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`0`;`Env_empty`;`cv:constant_val`;`nf:num`]SOURCE_CTORS_LOOKUP_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[injectivity "option";injectivity "constant_info"]);;
let SOURCE_RECORDED_CTOR_SELECTED_EXACT = prove
 (`!p outs cv nf.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) ==>
   ?m j closed.
    source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,nf,closed) /\
    MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`cv:constant_val`;`nf:num`]SOURCE_RECORDED_CTOR_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `n:num`(X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(n:num)=nf` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_STORED_COUNT THEN MAP_EVERY EXISTS_TAC[`source_allCtors p`;`cv:constant_val`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CTOR_ENTRY_STORED THEN
    MAP_EVERY EXISTS_TAC[`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`;`closed:kexpr`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC[`m:num`;`j:num`;`closed:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let source_ctor_entry_counts_theorems=[
 "SOURCE_CTOR_ENTRY_STORED",SOURCE_CTOR_ENTRY_STORED;
 "SOURCE_CTOR_STORED_COUNT",SOURCE_CTOR_STORED_COUNT;
 "SOURCE_RECORDED_CTOR_SELECTED_EXACT",SOURCE_RECORDED_CTOR_SELECTED_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ENTRY COUNTS VERIFIED] %s\n%!" name)source_ctor_entry_counts_theorems;;
